"""Resume the proper 256-cell AP search and, if it admits the five, the already saved 278-cell source search."""
import gzip
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
reductions = here.parents[2]
reference = reductions / "positive-cohorts/small-original-kernels/combined-1942/exterior-three/early-tail"
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
seeds = [3,19,32,57,80]

def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def git(p):
    data = p.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def replace(src, edits):
    for old, new in edits:
        assert src.count(old) == 1, old
        src = src.replace(old,new)
    return src

def solve(n):
    work=out/str(n)
    work.mkdir(exist_ok=True)
    rows=[[-a,-(a+d),-(a+2*d)] for d in range(1,(n-1)//2+1) for a in range(1,n-2*d+1)]
    positive=[[a+j*d for j in range(17)] for d in range(1,(n-1)//16+1) for a in range(1,n-16*d+1)]
    rows += positive
    cnf=work/"pure.cnf"
    cnf.write_text(f"p cnf {n} {len(rows)}\n"+"".join(" ".join(map(str,r))+" 0\n" for r in rows))
    assert git(reference/"resume.c")=="39fa201e0b85e9efc42f8393e4c65a7d5074a83e"
    assert git(reference/"audit.cpp")=="cc774578f54d49a3ac2a14a33f46a866e288bcda"
    c=replace((reference/"resume.c").read_text(),[("N=278",f"N={n}"),("declared!=21602",f"declared!={len(rows)}"),("edge_count!=2279",f"edge_count!={len(positive)}")])
    cpp=replace((reference/"audit.cpp").read_text(),[("n=278",f"n={n}"),("p cnf 278 21602",f"p cnf {n} {len(rows)}"),("cnt==21602&&pos.size()==2279",f"cnt=={len(rows)}&&pos.size()=={len(positive)}")])
    (work/"resume.c").write_text(c)
    (work/"audit.cpp").write_text(cpp)
    subprocess.run(["cc","-O3","-mpopcnt","-std=c11",str(work/"resume.c"),"-o",str(work/"resume")],check=True)
    subprocess.run(["c++","-O3","-std=c++17",str(work/"audit.cpp"),"-o",str(work/"audit")],check=True)
    def replay(p):
        z=json.loads(subprocess.check_output([str(work/"audit"),str(cnf),str(p),*map(str,seeds)]))
        assert z["nodes"]*2==p.stat().st_size
        return z
    original=here/f"pure{n}-prefix.u16"
    spec=json.loads((here/f"pure{n}-prefix.json").read_text())
    assert digest(original)==spec["sha256"] and spec["seed"]==seeds
    first=replay(original)
    assert first["nodes"]==260000 and first["open"]==spec["unresolved"], "initial source frontier differs"
    previous=original
    history=[]
    for index,extend in enumerate([3000000,10000000,32000000,72000000]):
        new=work/f"stage{index}.u16"
        cmd=[str(work/"resume"),str(cnf),str(previous),str(new),str(extend),*map(str,seeds)]
        result=subprocess.run(cmd,text=True,capture_output=True)
        assert result.returncode in (0,10,20),(result.returncode,result.stderr)
        with previous.open("rb") as p,new.open("rb") as q:
            for part in iter(lambda:p.read(1048576),b""):
                assert part==q.read(len(part))
        history.append({"command":cmd,"exit":result.returncode,"retained_prefix_sha256":digest(previous),
                        "source_sha256":digest(new),"words":new.stat().st_size//2,"stdout":result.stdout})
        if previous!=original:previous.unlink()
        previous=new
        if result.returncode:break
    record={"width":n,"seeds":seeds,"pure_rows":len(rows),"positive_APs":len(positive),"formula_sha256":digest(cnf),
            "history":history,"outcome":{0:"bounded",10:"model",20:"excluded"}[result.returncode]}
    if result.returncode==10:
        reds=list(map(int,result.stdout.splitlines()[-1].split()))
        cells=set(reds)
        assert set(seeds)<=cells and all(1<=x<=n for x in cells)
        assert all(any((abs(x) in cells)==(x>0) for x in c) for c in rows)
        record["actual_red_model"]=reds
    else:
        z=replay(previous)
        assert (not z["open"])==(result.returncode==20)
        record["full_independent_replay"]=z
    target=work/"original.u16.gz"
    with previous.open("rb") as p,target.open("wb") as q:
        with gzip.GzipFile(filename="",fileobj=q,mode="wb",mtime=0,compresslevel=3) as gz:
            shutil.copyfileobj(p,gz)
    previous.unlink()
    record["gzip_sha256"]=digest(target)
    (work/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print("PURE_FIVE_VERDICT",n,record["outcome"],history[-1]["words"],flush=True)
    return record["outcome"]

if solve(256)=="model":
    solve(278)
