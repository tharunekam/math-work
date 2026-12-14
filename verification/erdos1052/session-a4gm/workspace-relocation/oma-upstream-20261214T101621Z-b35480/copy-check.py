#!/usr/bin/env python3
"""Preserve this session's oma-upstream checkout; verify before any cutover."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, shutil, stat, subprocess, time

def bind(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda:f.read(4*1024*1024),b""):h.update(chunk)
    s=path.lstat()
    return {"kind":"file","bytes":s.st_size,"sha256":h.hexdigest(),"mode":stat.S_IMODE(s.st_mode)}

def manifest(root):
    out={}
    for current,dirs,files in os.walk(root,followlinks=False):
        for name in dirs+files:
            p=Path(current)/name;s=p.lstat();rel=str(p.relative_to(root))
            if stat.S_ISLNK(s.st_mode):
                out[rel]={"kind":"symlink","target":os.readlink(p),"mode":stat.S_IMODE(s.st_mode)}
            elif stat.S_ISREG(s.st_mode):
                out[rel]=bind(p)
            elif stat.S_ISDIR(s.st_mode):
                out[rel]={"kind":"directory","mode":stat.S_IMODE(s.st_mode)}
            else:raise RuntimeError("special file: "+str(p))
    return out

def save(p,x):
    p.write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")

def git_snapshot(root):
    records=[]
    for arguments in (["rev-parse","HEAD"],["rev-parse","--show-toplevel"],
                      ["rev-parse","--git-common-dir"],
                      ["status","--porcelain=v1","--untracked-files=all"]):
        argv=["git","--no-optional-locks","-C",str(root),*arguments]
        p=subprocess.run(argv,capture_output=True,timeout=30)
        records.append({"argv":argv,"exit_code":p.returncode,
                        "stdout":p.stdout.decode(),"stderr":p.stderr.decode()})
        if p.returncode:raise RuntimeError("Git read failed")
    return records

def space(path):
    s=os.statvfs(path)
    return {"path":str(path),"free_bytes":s.f_bavail*s.f_frsize,"free_inodes":s.f_favail}

def main():
    a=argparse.ArgumentParser();a.add_argument("--source",type=Path,required=True)
    a.add_argument("--destination",type=Path,required=True);a.add_argument("--evidence",type=Path,required=True)
    args=a.parse_args();src,dst,out=args.source,args.destination,args.evidence
    started=time.monotonic()
    report={"session_id":"sess-20261214-0603-a4gm","phase":"copy-and-verify",
            "source":str(src),"destination":str(dst),"started_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "source_deleted":False,"cutover_performed":False,"success":False}
    try:
        assert src.is_dir() and not src.is_symlink() and not dst.exists()
        st=src.lstat();report["source_identity"]={"device":st.st_dev,"inode":st.st_ino}
        report["space_before"]=[space(src.parent),space(dst.parent)]
        assert report["space_before"][1]["free_bytes"]>1024*1024*1024
        before=manifest(src);save(out/"source-before-manifest.json",before)
        g0=git_snapshot(src);save(out/"source-before-git.json",g0)
        shutil.copytree(src,dst,symlinks=True,copy_function=shutil.copy2)
        after=manifest(src);copied=manifest(dst)
        save(out/"source-after-copy-manifest.json",after);save(out/"destination-manifest.json",copied)
        assert before==after==copied,"source changed or copied metadata/bytes differ"
        total=0;regular=0;links=0
        for rel,item in before.items():
            if item["kind"]=="file":
                with (src/rel).open("rb") as left,(dst/rel).open("rb") as right:
                    while True:
                        a=left.read(4*1024*1024);b=right.read(4*1024*1024)
                        assert a==b,"direct byte comparison failed: "+rel
                        if not a:break
                        total+=len(a)
                regular+=1
            elif item["kind"]=="symlink":
                assert os.readlink(src/rel)==os.readlink(dst/rel);links+=1
        g1=git_snapshot(src);g2=git_snapshot(dst)
        save(out/"source-after-copy-git.json",g1);save(out/"destination-git.json",g2)
        assert g0==g1,"source Git state changed"
        assert g0[0]["stdout"]==g2[0]["stdout"],"copied Git HEAD changed"
        assert g0[2]["stdout"]==g2[2]["stdout"]==".git\n","unexpected external Git common directory"
        assert g0[3]["stdout"]==g2[3]["stdout"],"copied Git status changed"
        assert Path(g2[1]["stdout"].strip()).resolve()==dst.resolve(),"copied Git worktree points elsewhere"
        report.update(success=True,directly_compared_regular_files=regular,
                      directly_compared_bytes=total,verified_symlinks=links,
                      manifest_entries=len(before),git_head=g0[0]["stdout"].strip(),
                      git_status=g0[3]["stdout"],space_after_copy=[space(src.parent),space(dst.parent)])
    except BaseException as e:
        report["error"]=repr(e)
    finally:
        report["elapsed_seconds"]=time.monotonic()-started
        report["finished_utc"]=datetime.datetime.now(datetime.timezone.utc).isoformat()
        save(out/"copy-verification.json",report);print(json.dumps(report),flush=True)
    return 0 if report["success"] else 1

if __name__=="__main__":raise SystemExit(main())
