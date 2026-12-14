#!/usr/bin/env python3
"""Validate and extract original artifact bytes without executing archive contents."""
from pathlib import Path, PurePosixPath
import datetime,hashlib,json,stat,time,zipfile
OUT=Path("/home/agent/.codex/skills/remote-skills/.math-runtime-sess-20261214-0603-a4gm/artifact-row727-original/verification/erdos1052/session-a4gm/row727/original-run-49251444694")
archive=OUT/"original-artifact.zip"
destination=OUT/"extracted"
def main():
    t=time.monotonic();report={"session_id":"sess-20261214-0603-a4gm","proof_executed":False,
        "started_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"success":False}
    try:
        assert not destination.exists()
        assert archive.stat().st_size==5900112
        assert hashlib.sha256(archive.read_bytes()).hexdigest()=="dae226edcfac0a1f4115cc3bff7491e810a96afd763c9042a53c77326dab3abd"
        with zipfile.ZipFile(archive) as z:
            infos=z.infolist();names=set();total=0;inventory=[]
            for info in infos:
                name=info.filename;p=PurePosixPath(name)
                assert name and "\\" not in name and not p.is_absolute() and ".." not in p.parts
                assert str(p)+("/" if info.is_dir() else "")==name
                assert name not in names;names.add(name)
                mode=(info.external_attr>>16)&0xFFFF;kind=stat.S_IFMT(mode)
                assert kind in (0,stat.S_IFREG,stat.S_IFDIR),"special ZIP member"
                assert not info.flag_bits&1,"encrypted ZIP entry"
                total+=info.file_size
            assert total<512*1024*1024 and len(infos)<10000
            destination.mkdir()
            for info in infos:
                p=destination/Path(*PurePosixPath(info.filename).parts)
                if info.is_dir():
                    p.mkdir(parents=True,exist_ok=True);continue
                p.parent.mkdir(parents=True,exist_ok=True)
                h=hashlib.sha256();n=0
                with z.open(info) as incoming,p.open("xb") as target:
                    while True:
                        chunk=incoming.read(1024*1024)
                        if not chunk:break
                        n+=len(chunk);assert n<=info.file_size
                        target.write(chunk);h.update(chunk)
                assert n==info.file_size
                inventory.append({"path":info.filename,"bytes":n,"compressed_bytes":info.compress_size,
                    "sha256":h.hexdigest(),"crc32":"%08x"%info.CRC})
        (OUT/"archive-inventory.json").write_text(json.dumps(inventory,indent=2,sort_keys=True)+"\n")
        report.update(success=True,zip_members=len(infos),regular_files=len(inventory),
            uncompressed_bytes=total,all_paths_safe_unique=True,all_payload_crc_checks=True,
            extraction=str(destination),
            inventory_sha256=hashlib.sha256((OUT/"archive-inventory.json").read_bytes()).hexdigest())
    except BaseException as e:report["error"]=repr(e)
    report["elapsed_seconds"]=time.monotonic()-t
    report["finished_utc"]=datetime.datetime.now(datetime.timezone.utc).isoformat()
    (OUT/"extraction-receipt.json").write_text(json.dumps(report,indent=2)+"\n")
    names=[x["path"] for x in inventory] if report["success"] else []
    wanted=("receipt.json","manifest.json","commands.json","run.py","verify.py","checkpoints.json","generator.json","source-manifest.json","result.json","request.json")
    print(json.dumps({"report":report,"top_levels":sorted({x.split("/")[0] for x in names}),
        "key_members":[x for x in names if x.split("/")[-1] in wanted],
        "lean_source_count":sum(x.endswith(".lean") for x in names),
        "first_members":names[:35]}))
    return 0 if report["success"] else 1
if __name__=="__main__":raise SystemExit(main())
