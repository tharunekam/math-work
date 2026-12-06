"""Portable, content-addressed archives of the original sources, kernel objects and commands."""
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

def pack(output,files,metadata):
    assert len(files)==len({p.name for p in files})
    saved={}
    with ZipFile(output,"w",compression=ZIP_DEFLATED,compresslevel=3,allowZip64=True) as z:
        for path in sorted(files):
            raw=path.read_bytes()
            saved[path.name]=sha256(raw).hexdigest()
            z.writestr(path.name,raw)
        z.writestr("manifest.json",json.dumps(dict(metadata,files=saved),sort_keys=True))
    return sha256(output.read_bytes()).hexdigest()

def restore(archive,build,expected):
    with ZipFile(archive) as z:
        doc=json.loads(z.read("manifest.json"))
        assert all(doc[k]==v for k,v in expected.items()),archive
        assert len(z.namelist())==len(set(z.namelist()))
        assert set(z.namelist())==set(doc["files"])|{"manifest.json"}
        for name,wanted in doc["files"].items():
            assert Path(name).name==name
            data=z.read(name)
            assert sha256(data).hexdigest()==wanted,name
            path=build/name
            if path.exists():
                assert path.read_bytes()==data,name
            else:
                path.write_bytes(data)
        return {k:v for k,v in doc.items() if k!="files"}
