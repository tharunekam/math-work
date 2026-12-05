"""Archive exactly the ordinary inputs and per-file zero-exit receipts of one locally verified root."""
from pathlib import Path
import argparse,hashlib,io,json,re,tarfile

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("work",type=Path);ap.add_argument("root",type=int);o=ap.parse_args()
    base=o.work.resolve();r=o.root;obj=base/"stream-objects";record=json.loads((obj/f"root-{r}.json").read_bytes())
    names=record["numerical_order"]+record["binding_order"]
    files={}
    for name in names:
        directory=base/("stream-bound" if name in record["binding_order"] else "stream-sources")
        source=(directory/(name+".lean")).read_bytes();receipt=(obj/(name+".checked.json")).read_bytes()
        meta=json.loads(receipt)
        if meta["exit"]!=0 or hashlib.sha256(source).hexdigest()!=meta["source_sha256"]:
            raise ValueError("unchecked source "+name)
        if hashlib.sha256((obj/(name+".olean")).read_bytes()).hexdigest()!=meta["object_sha256"]:
            raise ValueError("compiled object changed: "+name)
        for line in re.findall(r"depends on axioms: \[([^\]]*)\]",meta["stdout"]):
            if set(line.split(", "))-{"propext","Classical.choice","Quot.sound"}:raise ValueError("unapproved axiom in "+name)
        files["source/"+name+".lean"]=source
        files["receipts/"+name+".json"]=receipt
        files["receipts/"+name+".log"]=(obj/(name+".log")).read_bytes()
    final_name=names[-1]
    theorem=record["theorem"];receipt=json.loads(files["receipts/"+final_name+".json"])
    if "'"+theorem+"' depends on axioms:" not in receipt["stdout"]:
        raise ValueError("missing final kernel audit")
    rec=record.copy();rec["distinct_compressed_input_tags"]=rec.pop("geometric_references")
    rec["individual_mask_equations"]=sum(len(re.findall(r"(?m)^theorem mask\d+\b",v.decode())) for k,v in files.items() if re.search(r"ProjectionR\d+Masks\d+\.lean$",k))
    rec["geometry_pages"]=[int(s) for s in re.findall(r"import ProjectionPage(\d+)",files["source/"+names[-2]+".lean"].decode())]
    rec["ordered_modules"]=len(names);rec["source_prefix"]="source/";rec["receipt_prefix"]="receipts/"
    files["root.json"]=(json.dumps(rec,indent=2)+"\n").encode()
    parts=base/"verified-roots";parts.mkdir(exist_ok=True)
    archive=parts/f"retained-root-{r}-checked.tar.xz"
    with tarfile.open(archive,"w:xz",preset=3) as out:
        for n,buf in sorted(files.items()):
            m=tarfile.TarInfo(n);m.size=len(buf);m.mtime=0;m.mode=0o644
            out.addfile(m,io.BytesIO(buf))
    with tarfile.open(archive,"r:xz") as data:
        for n,buf in files.items():
            if data.extractfile(n).read()!=buf:raise ValueError("source round trip failed: "+n)
    rec["archive_sha256"]=hashlib.sha256(archive.read_bytes()).hexdigest();rec["archive_bytes"]=archive.stat().st_size
    (parts/f"root-{r}.json").write_text(json.dumps(rec,indent=2)+"\n")
    print(r,len(names),rec["individual_mask_equations"],rec["archive_sha256"],flush=True)
if __name__=="__main__":main()
