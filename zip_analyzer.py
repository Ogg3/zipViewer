#!/usr/bin/env python3
"""
ZIP File Analyzer - Comprehensive GUI Tool
Analyzes large ZIP files (up to 100GB) with advanced features
"""

import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog
import zipfile
import os
import threading
import subprocess
import platform
from datetime import datetime
from pathlib import Path
import tempfile
import shutil
import struct
import json


def load_magic_bytes():
    """
    Load magic bytes signatures from external JSON file.
    Falls back to minimal built-in signatures if file not found.
    """
    magic_bytes_file = os.path.join(os.path.dirname(__file__), 'magic_bytes.json')
    
    # Try to load from JSON file
    try:
        with open(magic_bytes_file, 'r', encoding='utf-8') as f:
            data = json.load(f)
        
        # Convert to the format expected by detect_file_type_by_magic
        magic_bytes = {}
        for category, entries in data.items():
            # Skip instruction/comment keys
            if category.startswith('_') or not isinstance(entries, list):
                continue
            
            signatures = []
            for entry in entries:
                # Handle array format: [hex_signature, format_name]
                if isinstance(entry, list) and len(entry) == 2:
                    hex_sig, name = entry
                    try:
                        # Convert hex string to bytes
                        sig_bytes = bytes.fromhex(hex_sig)
                        signatures.append((sig_bytes, name))
                    except ValueError:
                        print(f"Warning: Invalid hex signature '{hex_sig}' for {name}")
                        continue
            
            if signatures:
                magic_bytes[category] = signatures
        
        print(f"Loaded {sum(len(v) for v in magic_bytes.values())} file signatures from {magic_bytes_file}")
        return magic_bytes
        
    except FileNotFoundError:
        # Fallback to minimal built-in signatures
        print(f"Warning: {magic_bytes_file} not found. Using built-in signatures.")
        return {
            'Images': [
                (b'\xFF\xD8\xFF', 'JPEG'),
                (b'\x89\x50\x4E\x47\x0D\x0A\x1A\x0A', 'PNG'),
                (b'\x47\x49\x46\x38', 'GIF'),
            ],
            'Documents': [
                (b'\x25\x50\x44\x46', 'PDF'),
                (b'\xD0\xCF\x11\xE0\xA1\xB1\x1A\xE1', 'MS Office'),
            ],
            'Archives': [
                (b'\x50\x4B\x03\x04', 'ZIP'),
                (b'\x52\x61\x72\x21\x1A\x07', 'RAR'),
            ],
            'Videos': [],
            'Audio': [],
            'Code': [],
            'Other': []
        }
    except Exception as e:
        print(f"Error loading magic bytes: {e}. Using built-in signatures.")
        return {
            'Images': [(b'\xFF\xD8\xFF', 'JPEG'), (b'\x89\x50\x4E\x47', 'PNG')],
            'Documents': [(b'\x25\x50\x44\x46', 'PDF')],
            'Archives': [(b'\x50\x4B\x03\x04', 'ZIP')],
            'Videos': [], 'Audio': [], 'Code': [], 'Other': []
        }


# Load magic bytes on module import
MAGIC_BYTES = load_magic_bytes()


def detect_file_type_by_magic(zip_file, file_info):
    """
    Detect file type by reading magic bytes from the file in the ZIP archive.
    Returns tuple of (category, format_name)
    """
    try:
        # Read first 512 bytes (enough for most signatures)
        with zip_file.open(file_info.filename) as f:
            header = f.read(512)
        
        if not header:
            return ('Other', 'Empty file')
        
        # Check each category
        for category, signatures in MAGIC_BYTES.items():
            for signature, format_name in signatures:
                if header.startswith(signature):
                    # Special handling for ambiguous formats
                    if signature == b'\x52\x49\x46\x46':  # RIFF container
                        # Check if it's WAV, AVI, or WEBP
                        if len(header) >= 12:
                            riff_type = header[8:12]
                            if riff_type == b'WAVE':
                                return ('Audio', 'WAV')
                            elif riff_type == b'AVI ':
                                return ('Videos', 'AVI')
                            elif riff_type == b'WEBP':
                                return ('Images', 'WEBP')
                    
                    elif signature == b'\x50\x4B\x03\x04':  # ZIP-based formats
                        # Try to distinguish between ZIP, DOCX, XLSX, etc.
                        filename_lower = file_info.filename.lower()
                        if filename_lower.endswith('.docx') or filename_lower.endswith('.odt'):
                            return ('Documents', 'DOCX/ODT')
                        elif filename_lower.endswith('.xlsx') or filename_lower.endswith('.ods'):
                            return ('Documents', 'XLSX/ODS')
                        elif filename_lower.endswith('.pptx') or filename_lower.endswith('.odp'):
                            return ('Documents', 'PPTX/ODP')
                        else:
                            return ('Archives', 'ZIP')
                    
                    return (category, format_name)
        
        # If no magic bytes match, check if it's text
        try:
            # Try to decode as text
            header.decode('utf-8')
            # Check for common code file extensions as fallback
            ext = os.path.splitext(file_info.filename)[1].lower()
            code_extensions = ['.py', '.js', '.java', '.c', '.cpp', '.h', '.cs', 
                             '.php', '.html', '.css', '.xml', '.json', '.txt', 
                             '.md', '.sh', '.bat', '.yaml', '.yml', '.ini', '.cfg']
            if ext in code_extensions:
                return ('Code', f'Text/{ext[1:].upper()}')
            return ('Documents', 'Text file')
        except UnicodeDecodeError:
            pass
        
        return ('Other', 'Unknown binary')
        
    except Exception as e:
        # If we can't read the file, fall back to extension-based detection
        return ('Other', f'Error: {str(e)[:20]}')


class ZipAnalyzerTab:
    """Represents a single ZIP file analysis tab"""
    
    # Pagination constants
    FILES_PER_PAGE = 10000
    
    def __init__(self, parent_notebook, zip_path, tab_name=None):
        self.parent_notebook = parent_notebook
        self.zip_path = zip_path
        self.tab_name = tab_name or os.path.basename(zip_path)
        self.all_files = []
        self.filtered_files = []
        self.sort_column = 'name'
        self.sort_reverse = False
        
        # Pagination
        self.current_page = 0
        self.total_pages = 0
        
        # Create tab frame
        self.frame = ttk.Frame(parent_notebook)
        parent_notebook.add(self.frame, text=self.tab_name)
        
        self._create_widgets()
        self._load_zip_contents()
    
    def _create_widgets(self):
        """Create all widgets for this tab"""
        
        # Top toolbar
        toolbar = ttk.Frame(self.frame)
        toolbar.pack(fill=tk.X, padx=5, pady=5)
        
        # Search/Filter bar
        ttk.Label(toolbar, text="Search:").pack(side=tk.LEFT, padx=(0, 5))
        self.search_var = tk.StringVar()
        self.search_var.trace('w', lambda *args: self._apply_filter())
        search_entry = ttk.Entry(toolbar, textvariable=self.search_var, width=30)
        search_entry.pack(side=tk.LEFT, padx=(0, 10))
        
        # Filter options
        ttk.Label(toolbar, text="Type:").pack(side=tk.LEFT, padx=(0, 5))
        self.filter_type = tk.StringVar(value="All")
        type_combo = ttk.Combobox(toolbar, textvariable=self.filter_type, 
                                   values=["All", "Images", "Documents", "Archives", 
                                          "Videos", "Audio", "Code"], 
                                   width=12, state='readonly')
        type_combo.pack(side=tk.LEFT, padx=(0, 10))
        type_combo.bind('<<ComboboxSelected>>', lambda e: self._apply_filter())
        
        # Size filter
        ttk.Label(toolbar, text="Min Size:").pack(side=tk.LEFT, padx=(0, 5))
        self.min_size_var = tk.StringVar(value="0")
        min_size_entry = ttk.Entry(toolbar, textvariable=self.min_size_var, width=10)
        min_size_entry.pack(side=tk.LEFT, padx=(0, 5))
        ttk.Label(toolbar, text="KB").pack(side=tk.LEFT, padx=(0, 10))
        
        # Apply filter button
        ttk.Button(toolbar, text="Apply Filter", 
                   command=self._apply_filter).pack(side=tk.LEFT, padx=(0, 10))
        
        # Clear filter button
        ttk.Button(toolbar, text="Clear", 
                   command=self._clear_filter).pack(side=tk.LEFT, padx=(0, 10))
        
        # Export button
        ttk.Button(toolbar, text="Export Filtered", 
                   command=self._export_filtered).pack(side=tk.LEFT, padx=(0, 10))
        
        # Rename tab button
        ttk.Button(toolbar, text="Rename Tab", 
                   command=self._rename_tab).pack(side=tk.LEFT)
        
        # Info frame
        info_frame = ttk.Frame(self.frame)
        info_frame.pack(fill=tk.X, padx=5, pady=(0, 5))
        
        self.info_label = ttk.Label(info_frame, text="Loading...", 
                                    font=('TkDefaultFont', 9))
        self.info_label.pack(side=tk.LEFT)
        
        # Create treeview with scrollbars
        tree_frame = ttk.Frame(self.frame)
        tree_frame.pack(fill=tk.BOTH, expand=True, padx=5, pady=(0, 5))
        
        # Scrollbars
        vsb = ttk.Scrollbar(tree_frame, orient="vertical")
        hsb = ttk.Scrollbar(tree_frame, orient="horizontal")
        
        # Treeview
        self.tree = ttk.Treeview(tree_frame, 
                                 columns=('name', 'size', 'compressed', 'date', 'type', 'path'),
                                 show='headings',
                                 yscrollcommand=vsb.set,
                                 xscrollcommand=hsb.set)
        
        vsb.config(command=self.tree.yview)
        hsb.config(command=self.tree.xview)
        
        # Grid layout
        self.tree.grid(row=0, column=0, sticky='nsew')
        vsb.grid(row=0, column=1, sticky='ns')
        hsb.grid(row=1, column=0, sticky='ew')
        
        tree_frame.grid_rowconfigure(0, weight=1)
        tree_frame.grid_columnconfigure(0, weight=1)
        
        # Configure columns
        self.tree.heading('name', text='Name', command=lambda: self._sort_by('name'))
        self.tree.heading('size', text='Size', command=lambda: self._sort_by('size'))
        self.tree.heading('compressed', text='Compressed', command=lambda: self._sort_by('compressed'))
        self.tree.heading('date', text='Modified', command=lambda: self._sort_by('date'))
        self.tree.heading('type', text='Type', command=lambda: self._sort_by('type'))
        self.tree.heading('path', text='Path', command=lambda: self._sort_by('path'))
        
        self.tree.column('name', width=250)
        self.tree.column('size', width=100)
        self.tree.column('compressed', width=100)
        self.tree.column('date', width=150)
        self.tree.column('type', width=80)
        self.tree.column('path', width=300)
        
        # Context menu
        self.context_menu = tk.Menu(self.tree, tearoff=0)
        self.context_menu.add_command(label="Open with Default App", 
                                      command=self._open_with_default)
        self.context_menu.add_command(label="Open With...", 
                                      command=self._open_with_dialog)
        self.context_menu.add_separator()
        self.context_menu.add_command(label="Extract to...", 
                                      command=self._extract_file)
        self.context_menu.add_command(label="Copy Path", 
                                      command=self._copy_path)
        self.context_menu.add_separator()
        self.context_menu.add_command(label="Properties", 
                                      command=self._show_properties)
        
        self.tree.bind('<Button-3>', self._show_context_menu)
        self.tree.bind('<Double-Button-1>', self._on_double_click)
        
        # Pagination controls
        pagination_frame = ttk.Frame(self.frame)
        pagination_frame.pack(fill=tk.X, padx=5, pady=5)
        
        ttk.Button(pagination_frame, text="◄◄ First", 
                   command=lambda: self._goto_page(0)).pack(side=tk.LEFT, padx=2)
        ttk.Button(pagination_frame, text="◄ Previous", 
                   command=self._previous_page).pack(side=tk.LEFT, padx=2)
        
        self.page_label = ttk.Label(pagination_frame, text="Page 0 of 0 (0 items)")
        self.page_label.pack(side=tk.LEFT, padx=10)
        
        ttk.Button(pagination_frame, text="Next ►", 
                   command=self._next_page).pack(side=tk.LEFT, padx=2)
        ttk.Button(pagination_frame, text="Last ►►", 
                   command=self._goto_last_page).pack(side=tk.LEFT, padx=2)
        
        ttk.Label(pagination_frame, 
                 text=f"(Showing max {self.FILES_PER_PAGE:,} files per page)").pack(side=tk.LEFT, padx=20)
    
    def _load_zip_contents(self):
        """Load ZIP file contents in a background thread with progress bar"""
        # Create progress window
        progress_window = tk.Toplevel(self.frame)
        progress_window.title("Loading ZIP File")
        progress_window.geometry("400x120")
        progress_window.transient(self.frame)
        progress_window.grab_set()
        
        # Center the window
        progress_window.update_idletasks()
        x = (progress_window.winfo_screenwidth() // 2) - (400 // 2)
        y = (progress_window.winfo_screenheight() // 2) - (120 // 2)
        progress_window.geometry(f"400x120+{x}+{y}")
        
        # Progress label
        progress_label = ttk.Label(progress_window, text="Analyzing ZIP file...", 
                                   font=('TkDefaultFont', 10))
        progress_label.pack(pady=(20, 10))
        
        # Progress bar
        progress_bar = ttk.Progressbar(progress_window, mode='determinate', length=350)
        progress_bar.pack(pady=10)
        
        # File count label
        count_label = ttk.Label(progress_window, text="Files processed: 0", 
                               font=('TkDefaultFont', 9))
        count_label.pack(pady=5)
        
        def load():
            try:
                with zipfile.ZipFile(self.zip_path, 'r') as zf:
                    file_list = zf.infolist()
                    total_files = sum(1 for info in file_list if not info.is_dir())
                    processed = 0
                    
                    for info in file_list:
                        if not info.is_dir():
                            # Detect file type using magic bytes
                            file_category, file_format = detect_file_type_by_magic(zf, info)
                            
                            file_data = {
                                'name': os.path.basename(info.filename),
                                'path': info.filename,
                                'size': info.file_size,
                                'compressed': info.compress_size,
                                'date': datetime(*info.date_time).strftime('%Y-%m-%d %H:%M:%S'),
                                'type': file_category,
                                'format': file_format,
                                'info': info
                            }
                            self.all_files.append(file_data)
                            
                            # Update progress
                            processed += 1
                            if processed % 100 == 0 or processed == total_files:
                                progress = (processed / total_files) * 100
                                self.frame.after(0, lambda p=progress, c=processed: (
                                    progress_bar.config(value=p),
                                    count_label.config(text=f"Files processed: {c:,} of {total_files:,}")
                                ))
                
                # Update UI in main thread
                self.frame.after(0, lambda: (
                    progress_window.destroy(),
                    self._populate_tree()
                ))
                
            except Exception as e:
                self.frame.after(0, lambda: (
                    progress_window.destroy(),
                    messagebox.showerror("Error", f"Failed to load ZIP file:\n{str(e)}")
                ))
        
        thread = threading.Thread(target=load, daemon=True)
        thread.start()
    
    def _populate_tree(self, files=None):
        """Populate treeview with files (with pagination)"""
        if files is None:
            files = self.all_files
        
        self.filtered_files = files
        
        # Calculate pagination
        total_files = len(files)
        self.total_pages = max(1, (total_files + self.FILES_PER_PAGE - 1) // self.FILES_PER_PAGE)
        
        # Ensure current page is valid
        if self.current_page >= self.total_pages:
            self.current_page = max(0, self.total_pages - 1)
        
        # Get files for current page
        start_idx = self.current_page * self.FILES_PER_PAGE
        end_idx = min(start_idx + self.FILES_PER_PAGE, total_files)
        page_files = files[start_idx:end_idx]
        
        # Clear tree and populate with current page
        self.tree.delete(*self.tree.get_children())
        
        for file_data in page_files:
            self.tree.insert('', 'end',
                           values=(
                               file_data['name'],
                               self._format_size(file_data['size']),
                               self._format_size(file_data['compressed']),
                               file_data['date'],
                               file_data['type'],
                               file_data['path']
                           ),
                           tags=(file_data['path'],))
        
        # Update info label
        total_size = sum(f['size'] for f in files)
        compressed_size = sum(f['compressed'] for f in files)
        ratio = (1 - compressed_size / total_size) * 100 if total_size > 0 else 0
        
        self.info_label.config(
            text=f"Files: {len(files):,} / {len(self.all_files):,} | "
                 f"Total Size: {self._format_size(total_size)} | "
                 f"Compressed: {self._format_size(compressed_size)} | "
                 f"Compression: {ratio:.1f}%"
        )
        
        # Update pagination label
        showing_start = start_idx + 1 if total_files > 0 else 0
        showing_end = end_idx
        self.page_label.config(
            text=f"Page {self.current_page + 1} of {self.total_pages} "
                 f"(Showing {showing_start:,}-{showing_end:,} of {total_files:,} items)"
        )
    
    def _apply_filter(self):
        """Apply search and filter criteria"""
        search_term = self.search_var.get().lower()
        file_type = self.filter_type.get()
        
        try:
            min_size = float(self.min_size_var.get()) * 1024  # Convert KB to bytes
        except ValueError:
            min_size = 0
        
        filtered = []
        for file_data in self.all_files:
            # Search filter
            if search_term and search_term not in file_data['name'].lower() and \
               search_term not in file_data['path'].lower():
                continue
            
            # Type filter
            if file_type != "All" and file_data['type'] != file_type:
                continue
            
            # Size filter
            if file_data['size'] < min_size:
                continue
            
            filtered.append(file_data)
        
        # Reset to first page when filtering
        self.current_page = 0
        
        # Apply current sort
        filtered = self._sort_files(filtered, self.sort_column, self.sort_reverse)
        self._populate_tree(filtered)
    
    def _clear_filter(self):
        """Clear all filters"""
        self.search_var.set("")
        self.filter_type.set("All")
        self.min_size_var.set("0")
        self.current_page = 0  # Reset to first page
        self._populate_tree(self.all_files)
    
    def _next_page(self):
        """Navigate to next page"""
        if self.current_page < self.total_pages - 1:
            self.current_page += 1
            self._populate_tree(self.filtered_files)
    
    def _previous_page(self):
        """Navigate to previous page"""
        if self.current_page > 0:
            self.current_page -= 1
            self._populate_tree(self.filtered_files)
    
    def _goto_page(self, page):
        """Navigate to specific page"""
        if 0 <= page < self.total_pages:
            self.current_page = page
            self._populate_tree(self.filtered_files)
    
    def _goto_last_page(self):
        """Navigate to last page"""
        if self.total_pages > 0:
            self.current_page = self.total_pages - 1
            self._populate_tree(self.filtered_files)
    
    def _sort_by(self, column):
        """Sort treeview by column"""
        if self.sort_column == column:
            self.sort_reverse = not self.sort_reverse
        else:
            self.sort_column = column
            self.sort_reverse = False
        
        sorted_files = self._sort_files(self.filtered_files, column, self.sort_reverse)
        self._populate_tree(sorted_files)
    
    def _sort_files(self, files, column, reverse):
        """Sort files by specified column"""
        key_map = {
            'name': lambda x: x['name'].lower(),
            'size': lambda x: x['size'],
            'compressed': lambda x: x['compressed'],
            'date': lambda x: x['date'],
            'type': lambda x: x['type'],
            'path': lambda x: x['path'].lower()
        }
        
        return sorted(files, key=key_map.get(column, key_map['name']), reverse=reverse)
    
    def _format_size(self, size):
        """Format file size in human-readable format"""
        for unit in ['B', 'KB', 'MB', 'GB', 'TB']:
            if size < 1024.0:
                return f"{size:.2f} {unit}"
            size /= 1024.0
        return f"{size:.2f} PB"
    
    def _on_double_click(self, event):
        """Handle double-click on tree items"""
        item = self.tree.identify_row(event.y)
        if not item:
            return
        
        tags = self.tree.item(item, 'tags')
        
        if 'folder' in tags:
            # Toggle folder expansion
            current_state = self.tree.item(item, 'open')
            self.tree.item(item, open=not current_state)
        else:
            # Open file with default application
            self._open_with_default()
    
    def _show_context_menu(self, event):
        """Show context menu"""
        item = self.tree.identify_row(event.y)
        if item:
            self.tree.selection_set(item)
            tags = self.tree.item(item, 'tags')
            
            # Clear existing menu
            self.context_menu.delete(0, tk.END)
            
            if 'folder' in tags:
                # Folder context menu
                self.context_menu.add_command(label="Extract Folder...", 
                                            command=self._extract_folder)
                self.context_menu.add_command(label="Expand All", 
                                            command=lambda: self._expand_collapse_recursive(item, True))
                self.context_menu.add_command(label="Collapse All", 
                                            command=lambda: self._expand_collapse_recursive(item, False))
                self.context_menu.add_separator()
                self.context_menu.add_command(label="Copy Path", 
                                            command=self._copy_path)
                self.context_menu.add_command(label="Folder Properties", 
                                            command=self._show_folder_properties)
            else:
                # File context menu
                self.context_menu.add_command(label="Open with Default App",
                                              command=self._open_with_default)
                self.context_menu.add_command(label="Open With...", 
                                            command=self._open_with_dialog)
                self.context_menu.add_separator()
                self.context_menu.add_command(label="Extract to...", 
                                            command=self._extract_file)
                self.context_menu.add_command(label="Copy Path", 
                                            command=self._copy_path)
                self.context_menu.add_separator()
                self.context_menu.add_command(label="Properties", 
                                            command=self._show_properties)
            
            self.context_menu.post(event.x_root, event.y_root)
    
    def _get_selected_file(self):
        """Get currently selected file data"""
        selection = self.tree.selection()
        if not selection:
            return None
        
        item = selection[0]
        tags = self.tree.item(item, 'tags')
        
        # Check if it's a folder
        if 'folder' in tags:
            return None
        
        # Get the path from tags
        path = tags[0] if tags else None
        
        if not path:
            return None
        
        for file_data in self.all_files:
            if file_data['path'] == path:
                return file_data
        
        return None
    
    def _extract_to_temp(self, file_data):
        """Extract file to temporary directory"""
        temp_dir = tempfile.mkdtemp(prefix='zipanalyzer_')
        
        try:
            with zipfile.ZipFile(self.zip_path, 'r') as zf:
                # Extract file
                extracted_path = zf.extract(file_data['path'], temp_dir)
                return extracted_path
        except Exception as e:
            shutil.rmtree(temp_dir, ignore_errors=True)
            raise e
    
    def _open_with_default(self):
        """Open selected file with default application"""
        file_data = self._get_selected_file()
        if not file_data:
            return
        
        try:
            # Extract to temp
            temp_path = self._extract_to_temp(file_data)
            
            # Open with default app
            if platform.system() == 'Windows':
                os.startfile(temp_path)
            elif platform.system() == 'Darwin':  # macOS
                subprocess.run(['open', temp_path])
            else:  # Linux
                subprocess.run(['xdg-open', temp_path])
            
        except Exception as e:
            messagebox.showerror("Error", f"Failed to open file:\n{str(e)}")
    
    def _open_with_dialog(self):
        """Open selected file with Windows 'Open With' dialog or system default"""
        file_data = self._get_selected_file()
        if not file_data:
            return
        
        try:
            # Extract to temp
            temp_path = self._extract_to_temp(file_data)
            
            # Show "Open With" dialog
            if platform.system() == 'Windows':
                # Use rundll32 to show "Open With" dialog on Windows
                subprocess.run(['rundll32.exe', 'shell32.dll,OpenAs_RunDLL', temp_path])
            elif platform.system() == 'Darwin':  # macOS
                # On macOS, use open command (no direct "Open With" dialog equivalent)
                subprocess.run(['open', '-a', 'Finder', temp_path])
                messagebox.showinfo("Info", 
                    "File extracted to temp directory.\n"
                    "Right-click the file in Finder to open with a specific app.")
            else:  # Linux
                # On Linux, try to use xdg-open or show a dialog
                subprocess.run(['xdg-open', temp_path])
                
        except Exception as e:
            messagebox.showerror("Error", f"Failed to open file:\n{str(e)}")
    
    def _extract_file(self):
        """Extract selected file to chosen location"""
        file_data = self._get_selected_file()
        if not file_data:
            return
        
        # Ask for destination
        dest_path = filedialog.asksaveasfilename(
            title="Extract File As",
            initialfile=file_data['name']
        )
        
        if not dest_path:
            return
        
        try:
            with zipfile.ZipFile(self.zip_path, 'r') as zf:
                # Extract file content
                content = zf.read(file_data['path'])
                
                # Write to destination
                with open(dest_path, 'wb') as f:
                    f.write(content)
            
            messagebox.showinfo("Success", "File extracted successfully!")
            
        except Exception as e:
            messagebox.showerror("Error", f"Failed to extract file:\n{str(e)}")
    
    def _show_properties(self):
        """Show file properties dialog"""
        file_data = self._get_selected_file()
        if not file_data:
            return
        
        info = file_data['info']
        
        props = f"""File Properties:

Name: {file_data['name']}
Path: {file_data['path']}
Size: {self._format_size(file_data['size'])}
Compressed: {self._format_size(file_data['compressed'])}
Compression Ratio: {(1 - file_data['compressed'] / file_data['size']) * 100 if file_data['size'] > 0 else 0:.1f}%
Modified: {file_data['date']}
Type Category: {file_data['type']}
Detected Format: {file_data.get('format', 'Unknown')}
CRC32: {hex(info.CRC)}
Compress Type: {info.compress_type}
"""
        
        messagebox.showinfo("File Properties", props)
    
    def _export_filtered(self):
        """Export filtered files to a directory"""
        if not self.filtered_files:
            messagebox.showwarning("No Files", "No files to export!")
            return
        
        # Ask for destination directory
        dest_dir = filedialog.askdirectory(title="Select Destination Directory")
        if not dest_dir:
            return
        
        # Create progress window
        progress_window = tk.Toplevel(self.frame)
        progress_window.title("Exporting Files")
        progress_window.geometry("400x100")
        progress_window.transient(self.frame)
        
        ttk.Label(progress_window, text="Exporting files...").pack(pady=10)
        progress_bar = ttk.Progressbar(progress_window, length=350, mode='determinate')
        progress_bar.pack(pady=10)
        progress_label = ttk.Label(progress_window, text="0 / 0")
        progress_label.pack()
        
        def export():
            try:
                total = len(self.filtered_files)
                with zipfile.ZipFile(self.zip_path, 'r') as zf:
                    for i, file_data in enumerate(self.filtered_files):
                        # Update progress
                        progress_bar['value'] = (i + 1) / total * 100
                        progress_label.config(text=f"{i + 1} / {total}")
                        progress_window.update()
                        
                        # Extract file
                        dest_file = os.path.join(dest_dir, file_data['path'])
                        os.makedirs(os.path.dirname(dest_file), exist_ok=True)
                        
                        with open(dest_file, 'wb') as f:
                            f.write(zf.read(file_data['path']))
                
                progress_window.destroy()
                messagebox.showinfo("Success", 
                                  f"Exported {total} files to:\n{dest_dir}")
                
            except Exception as e:
                progress_window.destroy()
                messagebox.showerror("Error", f"Failed to export files:\n{str(e)}")
        
        # Start export in thread
        thread = threading.Thread(target=export, daemon=True)
        thread.start()
    
    def _extract_folder(self):
        """Extract entire folder to chosen location"""
        selection = self.tree.selection()
        if not selection:
            return
        
        item = selection[0]
        tags = self.tree.item(item, 'tags')
        
        if 'folder' not in tags:
            return
        
        folder_path = tags[0]
        
        # Ask for destination directory
        dest_dir = filedialog.askdirectory(title="Select Destination Directory")
        if not dest_dir:
            return
        
        # Get all files in this folder
        files_to_extract = []
        for file_data in self.all_files:
            if file_data['path'].startswith(folder_path + '/') or file_data['path'].startswith(folder_path):
                files_to_extract.append(file_data)
        
        if not files_to_extract:
            messagebox.showinfo("No Files", "No files found in this folder!")
            return
        
        # Create progress window
        progress_window = tk.Toplevel(self.frame)
        progress_window.title("Extracting Folder")
        progress_window.geometry("400x100")
        progress_window.transient(self.frame)
        
        ttk.Label(progress_window, text=f"Extracting folder: {os.path.basename(folder_path)}").pack(pady=10)
        progress_bar = ttk.Progressbar(progress_window, length=350, mode='determinate')
        progress_bar.pack(pady=10)
        progress_label = ttk.Label(progress_window, text="0 / 0")
        progress_label.pack()
        
        def extract():
            try:
                total = len(files_to_extract)
                with zipfile.ZipFile(self.zip_path, 'r') as zf:
                    for i, file_data in enumerate(files_to_extract):
                        # Update progress
                        progress_bar['value'] = (i + 1) / total * 100
                        progress_label.config(text=f"{i + 1} / {total}")
                        progress_window.update()
                        
                        # Extract file
                        dest_file = os.path.join(dest_dir, file_data['path'])
                        os.makedirs(os.path.dirname(dest_file), exist_ok=True)
                        
                        with open(dest_file, 'wb') as f:
                            f.write(zf.read(file_data['path']))
                
                progress_window.destroy()
                messagebox.showinfo("Success", 
                                  f"Extracted {total} files to:\n{dest_dir}")
                
            except Exception as e:
                progress_window.destroy()
                messagebox.showerror("Error", f"Failed to extract folder:\n{str(e)}")
        
        # Start extract in thread
        thread = threading.Thread(target=extract, daemon=True)
        thread.start()
    
    def _expand_collapse_recursive(self, item, expand):
        """Recursively expand or collapse tree items"""
        if expand:
            self.tree.item(item, open=True)
        else:
            self.tree.item(item, open=False)
        
        # Process children
        for child in self.tree.get_children(item):
            self._expand_collapse_recursive(child, expand)
    
    def _show_folder_properties(self):
        """Show folder properties dialog"""
        selection = self.tree.selection()
        if not selection:
            return
        
        item = selection[0]
        tags = self.tree.item(item, 'tags')
        
        if 'folder' not in tags:
            return
        
        folder_path = tags[0]
        
        # Count files and calculate sizes
        file_count = 0
        total_size = 0
        compressed_size = 0
        subfolder_count = 0
        
        for file_data in self.all_files:
            if file_data['path'].startswith(folder_path + '/'):
                file_count += 1
                total_size += file_data['size']
                compressed_size += file_data['compressed']
        
        # Count subfolders
        subfolders = set()
        for file_data in self.all_files:
            if file_data['path'].startswith(folder_path + '/'):
                relative_path = file_data['path'][len(folder_path)+1:]
                parts = relative_path.split('/')
                if len(parts) > 1:
                    subfolders.add(parts[0])
        
        subfolder_count = len(subfolders)
        
        ratio = (1 - compressed_size / total_size) * 100 if total_size > 0 else 0
        
        props = f"""Folder Properties:

Name: {os.path.basename(folder_path)}
Path: {folder_path}
Files: {file_count}
Subfolders: {subfolder_count}
Total Size: {self._format_size(total_size)}
Compressed: {self._format_size(compressed_size)}
Compression Ratio: {ratio:.1f}%
"""
        
        messagebox.showinfo("Folder Properties", props)
    
    def _copy_path(self):
        """Copy file or folder path to clipboard"""
        selection = self.tree.selection()
        if not selection:
            return
        
        item = selection[0]
        tags = self.tree.item(item, 'tags')
        path = tags[0] if tags else None
        
        if path:
            self.frame.clipboard_clear()
            self.frame.clipboard_append(path)
            messagebox.showinfo("Copied", "Path copied to clipboard!")
    
    def _rename_tab(self):
        """Rename this tab"""
        new_name = simpledialog.askstring("Rename Tab", 
                                         "Enter new tab name:",
                                         initialvalue=self.tab_name)
        if new_name:
            self.tab_name = new_name
            # Find tab index and update
            for i in range(self.parent_notebook.index('end')):
                if self.parent_notebook.nametowidget(
                    self.parent_notebook.tabs()[i]) == self.frame:
                    self.parent_notebook.tab(i, text=new_name)
                    break


class ZipAnalyzerApp:
    """Main application window"""
    
    def __init__(self, root):
        self.root = root
        self.root.title("ZIP File Analyzer")
        self.root.geometry("1200x700")
        
        # Set icon (if available)
        try:
            self.root.iconbitmap('icon.ico')
        except:
            pass
        
        self._create_menu()
        self._create_widgets()
        
        # Store tabs
        self.tabs = []
    
    def _create_menu(self):
        """Create menu bar"""
        menubar = tk.Menu(self.root)
        self.root.config(menu=menubar)
        
        # File menu
        file_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="File", menu=file_menu)
        file_menu.add_command(label="Open ZIP File...", 
                             command=self._open_zip_file, 
                             accelerator="Ctrl+O")
        file_menu.add_command(label="Open Multiple ZIP Files...", 
                             command=self._open_multiple_zip_files, 
                             accelerator="Ctrl+Shift+O")
        file_menu.add_separator()
        file_menu.add_command(label="Close Tab", 
                             command=self._close_current_tab, 
                             accelerator="Ctrl+W")
        file_menu.add_command(label="Close All Tabs", 
                             command=self._close_all_tabs)
        file_menu.add_separator()
        file_menu.add_command(label="Exit", 
                             command=self.root.quit, 
                             accelerator="Ctrl+Q")
        
        # Help menu
        help_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="Help", menu=help_menu)
        help_menu.add_command(label="About", command=self._show_about)
        
        # Keyboard shortcuts
        self.root.bind('<Control-o>', lambda e: self._open_zip_file())
        self.root.bind('<Control-Shift-O>', lambda e: self._open_multiple_zip_files())
        self.root.bind('<Control-w>', lambda e: self._close_current_tab())
        self.root.bind('<Control-q>', lambda e: self.root.quit())
    
    def _create_widgets(self):
        """Create main widgets"""
        
        # Toolbar
        toolbar = ttk.Frame(self.root)
        toolbar.pack(fill=tk.X, padx=5, pady=5)
        
        ttk.Button(toolbar, text="Open ZIP", 
                  command=self._open_zip_file).pack(side=tk.LEFT, padx=2)
        ttk.Button(toolbar, text="Open Multiple", 
                  command=self._open_multiple_zip_files).pack(side=tk.LEFT, padx=2)
        ttk.Button(toolbar, text="Close Tab", 
                  command=self._close_current_tab).pack(side=tk.LEFT, padx=2)
        
        ttk.Separator(toolbar, orient=tk.VERTICAL).pack(side=tk.LEFT, fill=tk.Y, padx=5)
        
        ttk.Label(toolbar, 
                 text="💡 Tip: Right-click for options | Double-click files to open, folders to expand").pack(side=tk.LEFT, padx=10)
        
        # Notebook for tabs
        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill=tk.BOTH, expand=True, padx=5, pady=(0, 5))
        
        # Status bar
        self.status_bar = ttk.Label(self.root, text="Ready", relief=tk.SUNKEN)
        self.status_bar.pack(fill=tk.X, side=tk.BOTTOM)
    
    def _open_zip_file(self):
        """Open a single ZIP file"""
        file_path = filedialog.askopenfilename(
            title="Select ZIP File",
            filetypes=[("ZIP Files", "*.zip"), ("All Files", "*.*")]
        )
        
        if file_path:
            self._add_zip_tab(file_path)
    
    def _open_multiple_zip_files(self):
        """Open multiple ZIP files"""
        file_paths = filedialog.askopenfilenames(
            title="Select ZIP Files",
            filetypes=[("ZIP Files", "*.zip"), ("All Files", "*.*")]
        )
        
        for file_path in file_paths:
            self._add_zip_tab(file_path)
    
    def _add_zip_tab(self, zip_path):
        """Add a new ZIP analysis tab"""
        try:
            tab = ZipAnalyzerTab(self.notebook, zip_path)
            self.tabs.append(tab)
            self.notebook.select(len(self.tabs) - 1)
            self.status_bar.config(text=f"Opened: {zip_path}")
        except Exception as e:
            messagebox.showerror("Error", f"Failed to open ZIP file:\n{str(e)}")
    
    def _close_current_tab(self):
        """Close currently selected tab"""
        current = self.notebook.select()
        if current:
            index = self.notebook.index(current)
            self.notebook.forget(current)
            if index < len(self.tabs):
                del self.tabs[index]
            self.status_bar.config(text="Tab closed")
    
    def _close_all_tabs(self):
        """Close all tabs"""
        if messagebox.askyesno("Confirm", "Close all tabs?"):
            for tab in self.notebook.tabs():
                self.notebook.forget(tab)
            self.tabs.clear()
            self.status_bar.config(text="All tabs closed")
    
    def _show_about(self):
        """Show about dialog"""
        about_text = """ZIP File Analyzer v1.0

A comprehensive tool for analyzing large ZIP files (up to 100GB).

Features:
• Multi-tab interface for multiple ZIP files
• Advanced search and filtering
• Sort by multiple criteria
• Open files with external applications
• Export filtered files
• Efficient memory handling for large files

Developed with Python & tkinter
"""
        messagebox.showinfo("About", about_text)


def main():
    """Main entry point"""
    root = tk.Tk()
    app = ZipAnalyzerApp(root)
    root.mainloop()


if __name__ == '__main__':
    main()
