"""Keep the pinned compiler and Init/Std interfaces in memory on a small disk."""
import hashlib
import gzip
import json
import os
from pathlib import Path
import shutil
import signal
import re
import errno
import subprocess
import sys
import tarfile
import time
import zstandard

base = Path(__file__).resolve().parent / "release4331"
base.mkdir(exist_ok=True)
url = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
expected = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
digest = hashlib.sha256()
download = subprocess.Popen(["curl", "-fsSL", "--max-time", "240", url], stdout=subprocess.PIPE)
locations = {}
dormant = {}
fds = []
links = []
total = 0

class HashedStream:
    def read(self, n):
        data = download.stdout.read(n)
        digest.update(data)
        return data

def needed(p):
    if p in {"bin/lean", "bin/leanchecker"}:
        return True
    if p.startswith("lib/lean/") and ".so" in p:
        return True
    if p.startswith("lib/") and p.count("/") == 1 and p.split("/")[-1].startswith(("libc++", "libunwind", "libatomic", "libgcc_s")):
        return ".so" in p
    if not p.startswith(("lib/lean/Std", "lib/lean/Init")):
        return False
    return p.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"))

try:
    with zstandard.ZstdDecompressor().stream_reader(HashedStream()) as rd, tarfile.open(mode="r|", fileobj=rd) as tar:
        for entry in tar:
            p = entry.name.partition("/")[2]
            if not needed(p):
                continue
            out = base / p
            out.parent.mkdir(parents=True, exist_ok=True)
            if out.is_symlink():
                out.unlink()
            if p == "bin/lean" and entry.isfile():
                with out.open("wb") as materialized:
                    shutil.copyfileobj(tar.extractfile(entry), materialized)
                out.chmod(entry.mode)
            elif entry.issym():
                out.symlink_to(entry.linkname)
            elif entry.isfile():
                fd = os.memfd_create("w382-lean-" + out.name)
                fds.append(fd)
                total += entry.size
                if total > 1150*1024*1024:
                    raise RuntimeError("Compiler runtime exceeds memory allowance")
                with os.fdopen(fd, "wb", closefd=False) as dst:
                    shutil.copyfileobj(tar.extractfile(entry), dst, length=1024*1024)
                locations[out] = fd
                os.utime(fd, ns=(1000,1000))
                os.fchmod(fd, entry.mode)
                out.symlink_to(f"/proc/{os.getpid()}/fd/{fd}")
            else:
                continue
            links.append(out)
        while rd.read(1024*1024):
            pass
    assert download.wait() == 0 and digest.hexdigest() == expected
    print(f"Lean 4.33.1 official release verified {expected}, {len(fds)} files, {total} bytes", flush=True)
    args = os.environ | {"LD_LIBRARY_PATH": str(base/"lib/lean") + ":" + str(base/"lib"),
                         "LEAN_SYSROOT": str(base)}
    subprocess.run([base/"bin/lean","--version"], env=args, check=True)
    print("Ready " + str(base), flush=True)
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))
    build = Path(__file__).resolve().parent / "local-build"
    queue = build / "requests"
    queue.mkdir(parents=True,exist_ok=True)
    args["LEAN_PATH"] = str(build)
    outputs = {}
    def output_file(name, raw=b""):
        target = build / (name + ".olean")
        if target.is_symlink() or target.exists():
            target.unlink()
        fd = os.memfd_create(name + ".olean")
        with os.fdopen(fd, "wb", closefd=False) as f:
            f.write(raw)
        fds.append(fd)
        target.symlink_to(f"/proc/{os.getpid()}/fd/{fd}")
        outputs[name] = fd
        return fd
    # An fd number is only meaningful inside the creating daemon process.
    for previous in build.glob("*.olean"):
        if previous.is_symlink():
            previous.unlink()
    # Start from a clean dependency graph. Only kernel output from this run is loaded.
    attempted = {}
    verified = {}
    cache_dir=build/"validated-cache"
    cache_dir.mkdir(exist_ok=True)
    def filehash(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    def dependencies(name):
        src=build/(name+".lean")
        if not src.exists():return []
        return [m for m in re.findall(r"^import ([A-Za-z0-9_.]+)\s*$",src.read_text(),re.M)
                if (build/(m+".lean")).is_file()]
    def fingerprint(name,seen=None):
        seen={} if seen is None else seen
        if name not in seen:
            deps=[(d,fingerprint(d,seen)) for d in dependencies(name)]
            value=[expected,filehash(build/(name+".lean")),deps]
            seen[name]=hashlib.sha256(json.dumps(value,separators=(",",":")).encode()).hexdigest()
        return seen[name]
    def restore(name):
        meta=cache_dir/(name+".json")
        obj=cache_dir/(name+".gz")
        if not meta.is_file() or not obj.is_file():return False
        try:
            data=json.loads(meta.read_bytes())
            if data["lineage"]!=fingerprint(name):return False
            raw=gzip.decompress(obj.read_bytes())
            if not raw or hashlib.sha256(raw).hexdigest()!=data["olean"]:return False
        except (ValueError,OSError,KeyError):return False
        output_file(name,raw)
        verified[name]=data["lineage"]
        attempted[name]=filehash(build/(name+".lean"))
        return True
    def compact_output(name,raw,lineage):
        if shutil.disk_usage(build).free < 9000000:return
        if sum(p.stat().st_size for p in cache_dir.glob("*.gz"))>13000000:return
        obj=cache_dir/(name+".gz")
        meta=cache_dir/(name+".json")
        try:
            packed=gzip.compress(raw,compresslevel=1,mtime=0)
            if shutil.disk_usage(build).free<len(packed)+6000000:return
            temp=obj.with_suffix(".tmp")
            temp.write_bytes(packed)
            temp.replace(obj)
            meta.write_text(json.dumps({"lineage":lineage,"olean":hashlib.sha256(raw).hexdigest()}))
        except OSError as e:
            if e.errno!=errno.ENOSPC:raise
    def pending_imports(name):
        schedule=[]
        seen=set()
        def walk(n):
            if n in seen:return
            seen.add(n)
            for dep in dependencies(n):walk(dep)
            if n!=name and attempted.get(n)!=filehash(build/(n+".lean")):
                if not restore(n):schedule.append(n)
        walk(name)
        return schedule
    def persist(path,value):
        while True:
            try:
                path.write_text(value)
                return
            except OSError as e:
                if e.errno!=errno.ENOSPC:raise
                time.sleep(2)
    session_tag = str(time.time_ns())
    session_ledger = build / ("available-" + session_tag + ".jsonl")
    smoke_src = build / "LeanRuntimeSmoke.lean"
    smoke_src.write_text("import Std\nexample (a b : Nat) (h : a+3 ≤ b) : a < b := by omega\n")
    smoke = subprocess.run([str(base/"bin/lean"), "-j1", smoke_src.name],cwd=build,env=args,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print("Smoke test",smoke.returncode,smoke.stdout[:2800],flush=True)
    if smoke.returncode: raise RuntimeError("Incomplete local standard-library runtime")
    saved = 0
    # Preserve rarely accessed official bytes compressed until a compiler invocation requests them.
    for filename, fd in list(locations.items()):
        if filename.suffix == ".so" or os.fstat(fd).st_atime_ns != 1000:
            continue
        if not any(tag in filename.name for tag in (".olean", ".ir")):continue
        contents=os.pread(fd, os.fstat(fd).st_size, 0)
        compact=zstandard.ZstdCompressor(level=1).compress(contents)
        dormant[str(filename)]=(compact,hashlib.sha256(contents).digest())
        saved += len(contents)-len(compact)
        filename.unlink()
        os.close(fd)
    print("Inactive official interfaces compressed:",len(dormant),"saved bytes",saved,flush=True)
    print("Worker accepting pinned-kernel modules", flush=True)
    deadline = time.monotonic() + 1800
    while time.monotonic() < deadline:
        for request in sorted(queue.glob("*.request")):
            name = request.read_text().strip()
            if not name.isidentifier():
                # Interrupted writers can leave an empty ticket until storage recovers.
                continue
            source = build / (name + ".lean")
            missing=pending_imports(name)
            if missing:
                for dep in missing:
                    depfile=queue/("0000dep_"+dep+".request")
                    if not depfile.exists():persist(depfile,dep+"\n")
                continue
            if shutil.disk_usage(build).free<1000000:
                time.sleep(2)
                continue
            log = request.with_suffix(".stdout")
            lineage=fingerprint(name)
            previous=outputs.get(name)
            previous_good=verified.get(name)==lineage
            outfd = output_file(name)
            command = [str(base/"bin/lean"), "-j1", "-o", name+".olean", name+".lean"]
            try:
                with log.open("w") as output:
                    for attempt in range(160):
                        child = subprocess.run(command, cwd=build, env=args, stdout=output,
                                               stderr=subprocess.STDOUT, timeout=900)
                        result = child.returncode
                        if result == 0:break
                        output.flush()
                        import re
                        matches=re.findall(r"failed to open file '([^']+)'",log.read_text())
                        missing=[f for f in dict.fromkeys(matches) if f in dormant]
                        if not missing:break
                        for f in missing:
                            packed,checksum=dormant.pop(f)
                            data=zstandard.ZstdDecompressor().decompress(packed)
                            assert hashlib.sha256(data).digest()==checksum
                            rest=os.memfd_create("w382-restored-"+Path(f).name)
                            with os.fdopen(rest,"wb",closefd=False) as dst: dst.write(data)
                            fds.append(rest);Path(f).symlink_to(f"/proc/{os.getpid()}/fd/{rest}")
                        output.seek(0);output.truncate()

            except subprocess.TimeoutExpired:
                result = 124
            target = build / (name + ".olean")
            produced = target.read_bytes() if result == 0 else b""
            if result == 0 and not produced:
                result = 74
                print(f"Compiler returned zero but no output artifact was available for {name}",flush=True)
            if result==0 and source.read_text().count("#print axioms ") > log.read_text().count("depends on axioms:")+log.read_text().count("does not depend on any axioms"):
                result=74
            if result==0:
                output_file(name,produced)
                verified[name]=lineage
                compact_output(name,produced,lineage)
                if previous is not None:os.close(previous)
            elif previous is not None and previous_good:
                target.unlink(missing_ok=True)
                target.symlink_to(f"/proc/{os.getpid()}/fd/{previous}")
                outputs[name]=previous
            else:
                target.unlink(missing_ok=True)
                outputs.pop(name,None);verified.pop(name,None)
                if previous is not None:os.close(previous)
            os.close(outfd)
            if result==74:
                print("Retrying incomplete output for",name,flush=True)
                time.sleep(2)
                continue
            attempted[name]=filehash(source)
            outcome = {"module":name,"source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
                       "command":command, "exit":result, "official_release_sha256":expected,
                       "stdout":log.read_text(),"olean_bytes":len(produced),"olean_sha256":hashlib.sha256(produced).hexdigest() if produced else None}
            if result == 0:
                with session_ledger.open("a") as ledger:
                    try: print(json.dumps({"module":name,"source":outcome["source_sha256"],"olean":outcome["olean_sha256"]}),file=ledger,flush=True)
                    except OSError as e:
                        if e.errno!=errno.ENOSPC:raise
            persist(request.with_suffix(".receipt"),json.dumps(outcome,indent=2)+"\n")
            persist(request.with_suffix(".exit"),str(result)+"\n")
            request.unlink()
            print(name, result, flush=True)
            deadline = time.monotonic() + 1200
        time.sleep(1)
finally:
    for p in links:
        if p.is_symlink():
            p.unlink(missing_ok=True)
