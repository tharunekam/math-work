"""Check the 68 transferred physical trees needed by the additional complete initial classes."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import gzip
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
FOREST=HERE.parent/"forest"
sys.path.insert(0,str(FOREST))
from check_full22 import assemble, geometry, read_json, render_group, unpack, verify, verify_base


def prove_deletions(build, stock):
    catalogue=read_json(HERE/"front-deletion-trees.json")
    requested=defaultdict(list)
    for item in catalogue["input"]:
        requested[item["part"]].append(item)
    records=[]
    for part,items in sorted(requested.items()):
        packed=(FOREST/"full22"/f"certificate-{part:02}.jsonl.gz").read_bytes()
        receipt=read_json(FOREST/"full22"/f"receipt-{part:02}.json")
        assert sha256(packed).hexdigest()==receipt["compressed_archive_sha256"]
        raw=gzip.decompress(packed)
        assert sha256(raw).hexdigest()==receipt["compressed_sha256"]
        lines=raw.splitlines()
        for item in items:
            word=item["word"]
            parent,tree=json.loads(lines[item["index"]])
            assert parent==item["source"] and parent.bit_count()==22
            assert parent-word==1<<item["removed"] and word.bit_count()==21
            canonical=json.dumps(tree,separators=(",",":")).encode()
            assert sha256(canonical).hexdigest()==item["tree_sha256"]
            records.append((word,tree))
    records.sort(key=lambda x:x[0])
    masks=[w for w,_ in records]
    assert len(set(masks))==len(masks)==68
    numeric=verify(records,population=21)
    for key,field in (("profiles","profiles"),("nodes","nodes"),("leaves","leaves"),("weighted_rows","weightedRows")):
        assert numeric[key]==catalogue["replay"][field]
    assert numeric["denominators"]=={int(d):v for d,v in catalogue["replay"]["denominators"].items()}

    # The original base includes generated theorems for all 1,510 affine rows.
    # Recompile their exact authenticated sources on the checker platform.
    with TemporaryDirectory() as directory:
        prior=Path(directory)
        unpack((FOREST/"full22/kernel22-base.tar.gz").read_bytes(),prior)
        base=verify_base(prior)
        for src in prior.glob("*.lean"):
            dst=build/src.name
            if dst.exists():
                assert dst.read_bytes()==src.read_bytes(), src.name
            else:
                shutil.copyfile(src,dst)
    compiled=set()
    def compile_module(module):
        if module in compiled or module=="Std":
            return
        src=build/(module+".lean")
        if not (build/(module+".olean")).is_file():
            for dep in stock.imports(src):
                compile_module(dep)
            stock.kernel(build,module)
        compiled.add(module)
    # The atom pages form an independent family above PackedForest.
    compile_module("PackedForest")
    compile_module("AdjacentBank")
    for page in base["pages"]:
        compile_module(page)
    identifiers={tuple(row):label for row,label in base["identifiers"]}
    rows=geometry()
    groups=[]
    for start in range(0,len(records),8):
        name=f"DeletedFront21Group{start//8:02}"
        render_group(range(start,min(start+8,len(records))),records,[[w] for w in masks],
                     rows,identifiers,base["pages"],build,name)
        groups.append(name)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda m:stock.kernel(build,m),groups))
    root="DeletedFront21Trees"
    assemble(groups,build,root,masks)
    stock.kernel(build,root)
    return root, masks, numeric
