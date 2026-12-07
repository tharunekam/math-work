"""Check frozen non-mark19 native rows with simultaneous signed-family incidence equalities.

Each completed native prefix has a replayed proof or a nonconclusive finite
test outcome. Inputs are local immutable files and prior flushed TSV rows resume.
"""
import argparse,hashlib,json,os,subprocess,sys
from pathlib import Path
def write(path,data):
    tmp=path.with_suffix(path.suffix+".tmp");tmp.write_bytes(data);os.replace(tmp,path)
def prefix(data,keys):
    out=[]
    for key,line in zip(keys,data.splitlines(keepends=True)):
        w=line.split()
        if not line.endswith(b"\n") or len(w)<4 or w[0]!=str(key).encode() or w[3] not in (b"E",b"C",b"U"):break
        out.append(line)
    return out
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("geometry",type=Path);p.add_argument("rows",type=Path);p.add_argument("input",type=Path);p.add_argument("dest",type=Path);p.add_argument("--mapped-next",type=Path);a=p.parse_args()
    a.dest.mkdir(parents=True,exist_ok=True);hs=a.geometry/"host-supply"
    data={};all_sigs=(a.input/"native-signatures.txt").read_bytes()
    for l in all_sigs.splitlines(keepends=True):
        ix=int(l.split()[0]);m=ix//8192;assert m not in (7,19,21);data.setdefault(m,[]).append((ix,l))
    for m,records in sorted(data.items(),key=lambda p:(len(p[1]),p[0])):
        path=lambda ext:a.dest/(f"mark-{m:02}."+ext)
        orig=b"".join(l for i,l in records);ks=[i for i,l in records]
        if path("json").exists():
            old=json.loads(path("json").read_bytes());assert old["hypotheses_sha256"]==hashlib.sha256(orig).hexdigest() and old["all_cases"]==len(ks)
            continue
        write(path("txt"),orig)
        cases=prefix(path("tsv").read_bytes(),ks) if path("tsv").exists() else []
        if path("work").exists() and path("remaining").exists():
            remaining=[int(l.split()[0]) for l in path("remaining").read_bytes().splitlines()]
            start=len(ks)-len(remaining);assert 0<=start<=len(cases) and remaining==ks[start:]
            extra=prefix(path("work").read_bytes(),remaining)
            common=min(len(cases)-start,len(extra));assert extra[:common]==cases[start:start+common]
            if start+len(extra)>len(cases):cases=cases[:start]+extra
        write(path("tsv"),b"".join(cases))
        if len(cases)<len(ks):
            if path("work").exists():path("work").unlink()
            write(path("remaining"),b"".join(l for i,l in records[len(cases):]))
            rc=subprocess.run([hs/("cross-mark-native-mapped" if a.mapped_next else "cross-mark-native"),a.geometry/"physical-1352-saturated.u8",a.geometry/"classes-1352.u32",a.geometry/"known.tsv",a.input/"mask.bin",path("remaining"),path("work"),*([a.mapped_next] if a.mapped_next else [])]).returncode
            if path("work").exists():cases+=prefix(path("work").read_bytes(),ks[len(cases):]);write(path("tsv"),b"".join(cases))
            if rc:raise RuntimeError((m,"saved",len(cases),rc))
        assert len(cases)==len(ks)
        subprocess.run([sys.executable,hs/"replay-cross-mark-native.py",a.geometry,a.rows,path("txt"),path("tsv"),path("json")],check=True)
        print("mark",m,"input",len(ks),json.loads(path("json").read_bytes())["outcomes"],flush=True)
if __name__=="__main__":main()
