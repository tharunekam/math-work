#!/usr/bin/env python3
"""Cut over only an already fully verified private checkout copy."""
from pathlib import Path
import datetime, importlib.util, json, os, shutil, stat, subprocess, time

OUT=Path("/home/agent/.codex/skills/remote-skills/.math-runtime-sess-20261214-0603-a4gm/session-evidence/oma-upstream-relocation-20261214T101621Z-b35480")
spec=importlib.util.spec_from_file_location("verified_copy_helpers",OUT/"copy-check.py")
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)

def active_users(roots):
    ancestry=set();pid=os.getpid()
    while pid>0 and pid not in ancestry:
        ancestry.add(pid)
        try:pid=int(Path("/proc",str(pid),"stat").read_text().split(") ",1)[1].split()[1])
        except (OSError,ValueError,IndexError):break
    def within(value):
        return any(value==str(root) or value.startswith(str(root)+"/") for root in roots)
    found=[]
    for proc in Path("/proc").iterdir():
        if not proc.name.isdigit() or int(proc.name) in ancestry:continue
        hits=[]
        for kind in ("cwd","exe"):
            try:
                value=os.readlink(proc/kind)
                if within(value):hits.append({"kind":kind,"target":value})
            except (OSError,ProcessLookupError):pass
        try:
            for fd in (proc/"fd").iterdir():
                try:
                    value=os.readlink(fd)
                    if within(value):hits.append({"kind":"fd","target":value})
                except (OSError,ProcessLookupError):pass
        except (OSError,ProcessLookupError):pass
        try:
            arguments=(proc/"cmdline").read_bytes()
            if any(str(root).encode() in arguments for root in roots):
                hits.append({"kind":"command_line_path_reference"})
        except (OSError,ProcessLookupError):pass
        try:
            for line in (proc/"maps").read_text().splitlines():
                parts=line.split(None,5)
                if len(parts)==6 and within(parts[-1]):
                    hits.append({"kind":"mapped_file","target":parts[-1]})
        except (OSError,ProcessLookupError):pass
        if hits:
            try:name=(proc/"comm").read_text().strip()
            except OSError:name="unknown"
            found.append({"pid":int(proc.name),"name":name,"references":hits})
    return found

def main():
    verification=json.loads((OUT/"copy-verification.json").read_bytes())
    assert verification["success"] and not verification["source_deleted"]
    src=Path(verification["source"]);dst=Path(verification["destination"])
    hold=src.with_name(src.name+".relocation-hold-"+OUT.name.removeprefix("oma-upstream-relocation-"))
    expected=json.loads((OUT/"source-before-manifest.json").read_bytes())
    original_git=json.loads((OUT/"source-before-git.json").read_bytes())
    report={"session_id":"sess-20261214-0603-a4gm","phase":"verified-cutover",
            "source_alias":str(src),"verified_destination":str(dst),"old_copy":str(hold),
            "started_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "success":False,"old_copy_removed":False,"operations":[]}
    t=time.monotonic();renamed=False;linked=False;deletion_started=False
    try:
        assert src.is_dir() and not src.is_symlink() and not hold.exists()
        assert dst.is_dir() and not dst.is_symlink()
        st=src.lstat()
        assert {"device":st.st_dev,"inode":st.st_ino}==verification["source_identity"]
        users=active_users([src,dst]);report["active_users_before"]=users
        assert not users,"checkout is currently in use; retain preserved duplicate"
        assert h.manifest(src)==expected==h.manifest(dst),"copy/source changed before cutover"
        g0=h.git_snapshot(src);g1=h.git_snapshot(dst)
        assert g0==original_git
        assert g0[0]["stdout"]==g1[0]["stdout"] and g0[3]["stdout"]==g1[3]["stdout"]
        report["space_before_cutover"]=[h.space(src.parent),h.space(dst.parent)]
        os.rename(src,hold);renamed=True
        report["operations"].append({"operation":"os.rename","source":str(src),"destination":str(hold),"result":"success"})
        os.symlink(str(dst),src,target_is_directory=True);linked=True
        report["operations"].append({"operation":"os.symlink","target":str(dst),"link":str(src),"result":"success"})
        assert src.is_symlink() and os.readlink(src)==str(dst) and src.resolve()==dst.resolve()
        assert h.manifest(src)==expected==h.manifest(hold)
        regular=0;total=0;links=0
        for rel,item in expected.items():
            if item["kind"]=="file":
                with (hold/rel).open("rb") as a,(src/rel).open("rb") as b:
                    while True:
                        left=a.read(4*1024*1024);right=b.read(4*1024*1024)
                        assert left==right,"post-cutover direct comparison failed: "+rel
                        if not left:break
                        total+=len(left)
                regular+=1
            elif item["kind"]=="symlink":
                assert os.readlink(hold/rel)==os.readlink(src/rel);links+=1
        alias_git=h.git_snapshot(src);h.save(OUT/"alias-git.json",alias_git)
        assert alias_git[0]["stdout"]==original_git[0]["stdout"]
        assert alias_git[3]["stdout"]==original_git[3]["stdout"]
        assert alias_git[2]["stdout"]==".git\n"
        assert Path(alias_git[1]["stdout"].strip()).resolve()==dst.resolve()
        users=active_users([hold]);report["active_users_old_copy_before_removal"]=users
        assert not users,"old copy gained a user; retain it"
        assert h.manifest(hold)==expected,"old copy changed; retain it"
        assert hold.parent==Path("/workspace/scratch/423311be99f4")
        assert not hold.is_symlink() and hold.lstat().st_ino==verification["source_identity"]["inode"]
        report["post_cutover_directly_verified_regular_files"]=regular
        report["post_cutover_directly_verified_bytes"]=total
        report["post_cutover_verified_symlinks"]=links
        report["verified_before_old_copy_removal"]=True
        h.save(OUT/"pre-removal-verification.json",report)
        deletion_started=True
        shutil.rmtree(hold)
        report["old_copy_removed"]=not hold.exists()
        report["operations"].append({"operation":"shutil.rmtree","path":str(hold),"condition":"all bytes/links/Git state verified and alias working","result":"success"})
        assert src.is_symlink() and src.resolve()==dst.resolve() and not hold.exists()
        final_git=h.git_snapshot(src);h.save(OUT/"final-alias-git.json",final_git)
        assert final_git[0]["stdout"]==original_git[0]["stdout"] and final_git[3]["stdout"]==original_git[3]["stdout"]
        assert h.manifest(src)==expected
        report.update(success=True,git_head=final_git[0]["stdout"].strip(),git_status=final_git[3]["stdout"],
                      scratch_bytes_recovered=h.space(src.parent)["free_bytes"]-report["space_before_cutover"][0]["free_bytes"])
    except BaseException as error:
        report["error"]=repr(error)
        if not deletion_started:
            if linked and src.is_symlink() and os.readlink(src)==str(dst):
                src.unlink();linked=False;report["rollback_alias_removed"]=True
            if renamed and hold.exists() and not src.exists():
                os.rename(hold,src);report["rollback_original_restored"]=True
    finally:
        report["elapsed_seconds"]=time.monotonic()-t
        report["finished_utc"]=datetime.datetime.now(datetime.timezone.utc).isoformat()
        report["space_after"]=[h.space(src.parent),h.space(dst.parent)]
        h.save(OUT/"cutover-verification.json",report);print(json.dumps(report),flush=True)
    return 0 if report["success"] else 1

if __name__=="__main__":raise SystemExit(main())
