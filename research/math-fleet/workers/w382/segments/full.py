"""Regenerate the full ordinary-kernel clause proof from the pinned W382 resolution archive."""
from gzip import GzipFile
from hashlib import sha1,sha256
from io import BytesIO
import json
from pathlib import Path
import sys

from generate import segment,sources
from geometry import wires,original
from partition_replay import FORMULA,GRAPH,bits,resolve
from annotate_cnf import build,dimacs

HERE=Path(__file__).resolve().parent
PREFIX="Archive45"
N=45
K=23
SOURCE_SIZE=32
VALUE_SIZE=512
PROOF_SIZE=128

def archive_bytes(directory):
    manifest=json.loads((directory/"manifest.json").read_bytes())
    parts=[]
    for item in manifest["parts"]:
        data=(directory/item["name"]).read_bytes()
        assert len(data)==item["size"] and sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==item["sha"]
        parts.append(data)
    archive=b"".join(parts)
    assert sha256(archive).hexdigest()==manifest["sha256"]=="fd950209e59dd7661007161f8448a56d807b6fa8564a2523afbe1766708a2e67"
    return archive


def generate(archive,out,prefix=PREFIX):
    masks=[int(x.split()[0]) for x in (HERE.parent/"search/odd-maxima23.tsv").read_text().splitlines()]
    tags,rows=build(N,K,masks);assert sha256(dimacs(tags,rows)).hexdigest()==FORMULA
    vals=[bits(row) for _,row in rows];first=len(vals);pending=[];steps=[];h=sha256();ops=0
    if isinstance(out,Path):out.mkdir(parents=True,exist_ok=True)
    def emit():
        m,local=segment(out,prefix,len(vals)-len(pending),pending,len(steps))
        steps.append(dict(module=m,local=local.removesuffix(".sound"),first=len(vals)-len(pending),stop=len(vals)))
    with GzipFile(fileobj=BytesIO(archive)) as stream:
        for line in stream:
            h.update(line);chain=json.loads(line);assert chain and all(0<=i<len(vals) for i in chain)
            c=vals[chain[0]]
            for j in chain[1:]:c=resolve(c,vals[j])
            vals.append(c);ops+=len(chain)-1;pending.append(chain)
            if len(pending)==PROOF_SIZE:emit();pending=[]
    if pending:emit()
    assert h.hexdigest()==GRAPH and ops==5525286 and len(vals)==145282 and vals[-1]==(0,0)
    data=sources(out,prefix,vals,VALUE_SIZE);tags_module=wires(out,prefix,tags)
    inputs=[original(out,prefix,N,K,i,rows[i:i+SOURCE_SIZE],i//SOURCE_SIZE) for i in range(0,first,SOURCE_SIZE)]
    assert [m for r in inputs for m in r["words"]]==masks
    return dict(vectors=data[:-1],table=data[-1],wires=tags_module,inputs=inputs,steps=steps,
                supports=masks,operations=ops,source_count=first,derived_count=len(vals)-first,
                terminal_id=len(vals)-1,formula_sha256=FORMULA,graph_sha256=GRAPH)

if __name__=="__main__":
    source,out=Path(sys.argv[1]),Path(sys.argv[2])
    data=archive_bytes(source) if source.is_dir() else source.read_bytes()
    result=generate(data,out)
    (out/"manifest.json").write_text(json.dumps(result,separators=(",",":"))+"\n")
    print("Shared vector modules, input groups, resolution groups, resolutions:",
          len(result["vectors"]),len(result["inputs"]),len(result["steps"]),result["operations"])
