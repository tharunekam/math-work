#!/usr/bin/env python3
"""Read a validated ZIP evidence tree in memory through the unchanged bundle reader.

Only the filesystem access functions in an isolated imported bundles module are
temporarily redirected. Proof, runtime, source and axiom authentication functions
are unchanged. Real control/plan paths continue through the original readers.
"""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import zipfile

def byte_binding(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+bytes([0])+data).hexdigest()}

def safe_relative(name):
    if not isinstance(name,str) or not name or any(x in name for x in ("\\",":","\0","\n","\r")):
        raise ValueError("Invalid in-memory evidence path")
    path=PurePosixPath(name)
    if path.is_absolute() or any(x in ("",".","..") for x in name.split("/")):
        raise ValueError("Noncanonical or escaping in-memory evidence path")
    return path

class MemoryFile:
    """A read-only file returned by file_at; ordinary Path arguments also work."""
    def __init__(self, owner, path):
        self.owner=owner
        self.path=Path(path)
    def __fspath__(self):
        return str(self.path)
    def __str__(self):
        return str(self.path)
    @property
    def name(self):
        return self.path.name
    def read_bytes(self):
        return self.owner.read_bytes(self.path)
    def read_text(self,encoding="utf-8",errors="strict"):
        return self.read_bytes().decode(encoding,errors)

class MemoryEvidence:
    PATCHED=("file_at","all_files","read_json","binding","require_binding")
    def __init__(self,bundles,archive,virtual_root):
        self.bundles=bundles
        self.root=Path(virtual_root).resolve()
        if self.root.exists() or self.root.is_symlink():
            raise ValueError("Virtual evidence root must not exist on disk")
        self.data={}
        self.directory_names=set()
        self.member_bindings=[]
        seen=set();total=0
        with zipfile.ZipFile(archive) as z:
            members=z.infolist()
            if not 0<len(members)<=20000:
                raise ValueError("ZIP member count bound")
            for item in members:
                directory=item.is_dir()
                name=item.filename[:-1] if directory else item.filename
                safe_relative(name)
                if name in seen or item.flag_bits & 1:
                    raise ValueError("Duplicate or encrypted ZIP member")
                seen.add(name)
                mode=stat.S_IFMT(item.external_attr>>16)
                if mode not in (0,stat.S_IFREG,stat.S_IFDIR):
                    raise ValueError("Special ZIP member")
                if directory:
                    if mode==stat.S_IFREG:raise ValueError("File mode on directory")
                    self.directory_names.add(name)
                    continue
                if mode==stat.S_IFDIR or not 0<=item.file_size<=32*1024*1024:
                    raise ValueError("Invalid ZIP file mode or size")
                total+=item.file_size
                if total>256*1024*1024:raise ValueError("Expanded ZIP byte bound")
                raw=z.read(item)
                if len(raw)!=item.file_size:raise ValueError("ZIP member byte count differs")
                self.data[name]=raw
                self.member_bindings.append({"path":name,**byte_binding(raw)})
        for name in self.data:
            parts=PurePosixPath(name).parts
            if any("/".join(parts[:i]) in self.data for i in range(1,len(parts))):
                raise ValueError("File used as a ZIP parent directory")
        if self.directory_names & set(self.data):
            raise ValueError("ZIP directory/file collision")
        for name in self.directory_names:
            parts=PurePosixPath(name).parts
            if any("/".join(parts[:i]) in self.data for i in range(1,len(parts))):
                raise ValueError("File used as a ZIP directory ancestor")
        self.summary={"members":len(members),"files":len(self.data),
                      "expanded_bytes":total,"extracted_to_disk":False}
        self.originals=None

    def relative(self,path):
        absolute=Path(os.fspath(path)).resolve()
        try:relative=absolute.relative_to(self.root)
        except ValueError:return None
        return relative.as_posix() if relative.parts else ""

    def read_bytes(self,path):
        name=self.relative(path)
        if name is None:raise ValueError("Path is outside virtual evidence")
        if name not in self.data:raise FileNotFoundError(str(path))
        return self.data[name]

    def file_at(self,root,value):
        safe_relative(value)
        base=self.relative(root)
        if base is None:return self.originals["file_at"](root,value)
        name=base+"/"+value if base else value
        if name not in self.data:raise FileNotFoundError(name)
        return MemoryFile(self,self.root.joinpath(*PurePosixPath(name).parts))

    def all_files(self,root):
        base=self.relative(root)
        if base is None:return self.originals["all_files"](root)
        prefix=base+"/" if base else ""
        return sorted(name[len(prefix):] for name in self.data if name.startswith(prefix))

    def read_json(self,path):
        if self.relative(path) is None:return self.originals["read_json"](path)
        return json.loads(self.read_bytes(path))

    def binding(self,path):
        if self.relative(path) is None:return self.originals["binding"](path)
        return byte_binding(self.read_bytes(path))

    def require_binding(self,path,expected):
        if self.relative(path) is None:return self.originals["require_binding"](path,expected)
        got=self.binding(path)
        if any(got[key]!=expected[key] for key in ("bytes","sha256","git_blob")):
            raise ValueError("In-memory evidence binding differs: "+str(path))
        return got

    def __enter__(self):
        if self.originals is not None:raise ValueError("Evidence adapter already active")
        self.originals={name:getattr(self.bundles,name) for name in self.PATCHED}
        for name in self.PATCHED:setattr(self.bundles,name,getattr(self,name))
        return self

    def __exit__(self,kind,value,traceback):
        if self.originals is None:raise ValueError("Evidence adapter was not active")
        for name,method in self.originals.items():setattr(self.bundles,name,method)
        self.originals=None
        return False
