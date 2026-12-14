#!/usr/bin/env python3
"""Recover the complete original artifact to a new directory and authenticate it, without Lean."""
import argparse,hashlib,json,shutil,stat,subprocess,sys,zipfile
from pathlib import Path,PurePosixPath
SHA="dae226edcfac0a1f4115cc3bff7491e810a96afd763c9042a53c77326dab3abd"
META=["archive-inventory.json","run.json","jobs.json","artifacts.json","artifact.json","job.log","external-bindings.json","authenticate.py"]
def main():
    p=argparse.ArgumentParser();p.add_argument("--archive-directory",type=Path,default=Path(__file__).resolve().parent);p.add_argument("--destination",required=True,type=Path);a=p.parse_args()
    src=a.archive_directory.resolve();dst=a.destination.resolve()
    assert not dst.exists(),"Choose a fresh directory; historical evidence is never overwritten."
    data=(src/"original-artifact.zip").read_bytes()
    assert len(data)==5900112 and hashlib.sha256(data).hexdigest()==SHA
    with zipfile.ZipFile(src/"original-artifact.zip") as z:
        infos=z.infolist();assert len(infos)==365 and sum(i.file_size for i in infos)==22014901
        names=set()
        for i in infos:
            q=PurePosixPath(i.filename);mode=(i.external_attr>>16)&0xffff
            assert not q.is_absolute() and ".." not in q.parts and str(q)==i.filename and "\\" not in i.filename
            assert i.filename not in names and stat.S_IFMT(mode) in (0,stat.S_IFREG) and not i.flag_bits&1
            names.add(i.filename)
        dst.mkdir(parents=True)
        shutil.copyfile(src/"original-artifact.zip",dst/"original-artifact.zip")
        for name in META:shutil.copyfile(src/name,dst/name)
        for i in infos:
            q=dst/"extracted"/Path(*PurePosixPath(i.filename).parts);q.parent.mkdir(parents=True,exist_ok=True)
            q.write_bytes(z.read(i))
    return subprocess.run([sys.executable,"-I",str(dst/"authenticate.py"),"--evidence",str(dst)],check=False).returncode
if __name__=="__main__":raise SystemExit(main())

