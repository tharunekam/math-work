"""Replay raw PARI or normalized ECPP chains with GMP and exact recursive Lucas leaves."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
import json
from pathlib import Path
import subprocess

def sha(path):
    return sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_bytes())

def tagged(name, path):
    spec = spec_from_file_location(name,path)
    module = module_from_spec(spec);spec.loader.exec_module(module)
    return module

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path);parser.add_argument("certificates",type=Path)
    parser.add_argument("output",type=Path);parser.add_argument("--binary",type=Path,required=True)
    parser.add_argument("--palette",type=Path,required=True);parser.add_argument("--radius",type=int,choices=[32,64,128],required=True)
    parser.add_argument("--jobs",type=int,default=2);parser.add_argument("--cache",type=Path,required=True)
    args=parser.parse_args()
    curves=tagged("affine",args.source/"certify-competing-residuals.py")
    radius=args.radius
    if radius in [32,64]:
        manifest=load(args.palette/"manifest.json")
        groups=[g for part in manifest["blocks" if radius==32 else "parts"] for g in load(args.palette/part)]
    else:
        groups=next(v["groups"] for v in load(args.palette/"prime-residual-candidates.json")["roots"] if v["B"]==128)
    expected=[str(g["r" if radius==128 else "p"]) for g in groups]
    assert len(expected)==len(set(expected))=={32:1433,64:5541,128:21}[radius]
    files=sorted(args.certificates.glob("block-*.json" if radius==32 else f"shell-B{radius}-block-*.json"))
    assert files
    args.cache.mkdir(parents=True,exist_ok=True)
    executable=str(args.binary.resolve())
    driver_sha=sha(Path(__file__));bin_sha=sha(args.binary)
    def verify(file):
        path=args.cache/(file.stem+".json");input_sha=sha(file)
        if path.is_file():
            rec=load(path)
            if (input_sha,driver_sha,bin_sha)==tuple(rec[k] for k in ["sha256","driver_sha256","binary_sha256"]):
                return rec
        items=load(file);payload=[];chain=[];ids=[];counts=[]
        for row in items:
            idx=row["index"]
            assert 0<=idx<len(expected)
            ids.append(idx)
            if radius==32:
                current=int(row["prime"]);assert str(current)==expected[idx]
                for n,t,s,a,(x,y) in row["steps"]:
                    n,t,s=map(int,(n,t,s)); assert n==current and s>0 and (n+1-t)%s==0
                    current=(n+1-t)//s
                    chain.append((n,current))
                    payload.append(" ".join(map(str,["R",n,t,s,a,x,y])))
                nodes={};curves.make_lucas(current,nodes);curves.verify_lucas(current,nodes)
                counts.append(len(row["steps"]))
            else:
                cert=row["certificate"];current=int(cert["prime"]);assert str(current)==expected[idx]
                for link in cert["links"]:
                    n,q,a,b,x,y=(int(link[key]) for key in ["n","q","a","b","x","y"])
                    assert n==current
                    current=q;chain.append((n,q))
                    payload.append(" ".join(map(str,["N",n,q,a,b,x,y])))
                assert cert["leaf"]==str(current)
                curves.verify_lucas(current,cert["lucas"])
                counts.append(len(cert["links"]))
            assert 1<current<2**64
        proc=subprocess.run([executable],input=("\n".join(payload)+"\n").encode(),capture_output=True,check=True)
        outputs=proc.stdout.splitlines();assert len(outputs)==len(payload)==sum(counts) and not proc.stderr
        operations=0
        for i,line in enumerate(outputs):
            vals=line.split();assert len(vals)==7 and (int(vals[0]),int(vals[1]))==chain[i]
            operations+=int(vals[-1])
        rec={"source":file.name,"sha256":input_sha,"driver_sha256":driver_sha,"binary_sha256":bin_sha,"indices":ids,
             "links":len(outputs),"operations":operations,"normalized_witness_stream_sha256":sha256(proc.stdout).hexdigest()}
        path.write_text(json.dumps(rec,separators=(",",":"))+"\n")
        print(file.name,len(ids),len(outputs),operations,flush=True)
        return rec
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        blocks=list(executor.map(verify,files))
    ids=[i for b in blocks for i in b["indices"]]
    assert len(ids)==len(set(ids)) and (radius==64 or set(ids)==set(range(len(expected))))
    out={"radius":radius,"certified_primes":len(ids),"links":sum(b["links"] for b in blocks),
         "affine_operations":sum(b["operations"] for b in blocks),"binary_sha256":bin_sha,"driver_sha256":driver_sha,
         "cpp_source_sha256":sha(args.binary.with_suffix(".cpp")),"exact_recursive_Lucas_leaf_checks":len(ids),"blocks":blocks,"exit":0}
    if radius in (32,64):
        out["designated_original_inputs_covered"]=sum(groups[i]["count"] for i in ids)
        out["entire_domain"]=manifest["domain"]
    args.output.write_text(json.dumps(out,indent=2)+"\n")
    print("COMPLETE",len(ids),out["links"],out["affine_operations"],out.get("designated_original_inputs_covered"),flush=True)

if __name__=="__main__":
    run()
