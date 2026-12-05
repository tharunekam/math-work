"""Replay the archived proof that neither input parity admits conductor weight at most nine."""
from argparse import ArgumentParser
from functools import lru_cache
import hashlib,importlib.util,json,subprocess,sys,tempfile,zipfile
from pathlib import Path

here=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def module(name,file):
    spec=importlib.util.spec_from_file_location(name,here/file)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

args=ArgumentParser(description=__doc__)
args.add_argument("archive",type=Path)
args.add_argument("unit_checker",type=Path)
args.add_argument("cover_checker",type=Path)
args.add_argument("--part",choices=["all","units","covers"],default="all")
args.add_argument("--shard",type=int,default=0)
args.add_argument("--shards",type=int,default=1)
args=args.parse_args()
assert 0<=args.shard<args.shards
base=module("conductor_base","conductor-wildcards.py")
search=module("wildcard_cover","wildcard-cover.py")
cases,G=base.factor_small(9,json.loads((here/"trial-hints.json").read_text()))
assert len(cases)==53 and G.bit_length()==116973
print("archive_sha256",hashlib.sha256(args.archive.read_bytes()).hexdigest(),flush=True)
with zipfile.ZipFile(args.archive) as z, tempfile.TemporaryDirectory() as td:
    rows=json.loads(z.read("manifest.json"))
    all_cases={(p,int(m)) for p in (0,1) for m in cases}
    assert len(rows)==106 and {(r["parity"],r["M"]) for r in rows}==all_cases
    if any(r["wildcards"]<r["original_quota"] for r in rows):
        bounds=module("period_prime_bounds","refine-period-quota.py")
        certfile=Path(td)/"primes.json"
        certfile.write_bytes(z.read("prime-certificates.json"))
        primes=bounds.exact_certificates([certfile])
    coverage={}
    for r in rows:
        group=r["points"]
        key=(r["parity"],r["scope"],r["M"] if r["scope"]=="individual" else 0)
        assert r["scope"] in ("global","individual")
        assert coverage.setdefault(group,key)==key
    points={name:json.loads(z.read(name)) for name in coverage}
    assert all(isinstance(a,list) and len(a)>0 and len(set(map(tuple,a)))==len(a) for a in points.values())
    if args.part in ("all","units"):
        for i,(name,(parity,scope,m)) in enumerate(sorted(coverage.items())):
            if i%args.shards!=args.shard:continue
            C=G if scope=="global" else int(cases[str(m)]["rem"])
            xy=points[name]
            data=f"{C} {parity} {len(xy)}\n"+"".join(f"{s} {t}\n" for s,t in xy)
            result=subprocess.run([str(args.unit_checker)],input=data,text=True,capture_output=True,check=True)
            print("units",name,result.stdout.strip(),flush=True)
    if args.part in ("all","covers"):
        cutoff={}
        for i,r in enumerate(rows):
            if i%args.shards!=args.shard:continue
            case=cases[str(r["M"])]
            assert r["primes"]==len(case["ps"]) and r["original_quota"]==case["quota"]
            q=r["wildcards"]
            assert 0<=q<=case["quota"]
            if q<case["quota"]:
                if r["M"] not in cutoff:cutoff[r["M"]]=bounds.refine(case,r["M"],primes)["quota"]
                assert cutoff[r["M"]]<=q
            n=r["samples"]
            xy=points[r["points"]][:n]
            assert len(xy)==n
            vals=[base.fibonacci_pair(s)[0]+base.fibonacci_pair(t)[0]**2 for s,t in xy]
            assert len(set(vals))==n
            columns=[]
            for p in case["ps"]:
                raw=[v%p for v in vals]
                labels={v:j for j,v in enumerate(sorted(set(raw)))}
                columns.append([labels[v] for v in raw])
            verdict=search.run(args.cover_checker,n,q,columns)
            assert verdict["feasible"] is False
            print("excluded",r["parity"],r["M"],n,q,verdict["nodes"],verdict["cuts"],flush=True)
print("complete",args.part,args.shard,args.shards,flush=True)
