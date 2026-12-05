"""Materialize bounded order-12 predecessor proofs using the original integer witnesses."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
from compact_stage import build_stage
from materialize_classifications import data, git, group_sources, raw_rows, require, shape
from prepare_predecessor import inventory


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--index",action="append",type=int)
    parser.add_argument("--complete",action="store_true")
    parser.add_argument("--threshold",type=int,default=16)
    parser.add_argument("--leaf-width",type=int,default=8)
    parser.add_argument("--name",default="ThirteenE174Classification")
    args=parser.parse_args()
    selected=set(args.index) if args.index else None
    require(args.complete or selected,"Specify a complete or exact partial collection")
    require(not args.complete or selected is None,"Complete and partial selections conflict")
    folder=args.out/"FleetHelpers"
    require(not folder.exists() or not any(folder.iterdir()),"Output must be fresh")
    folder.mkdir(parents=True,exist_ok=True)
    for path in (args.corpus/"support/FleetHelpers").glob("*.lean"):
        shutil.copyfile(path,folder/path.name)
    cases={}
    for row,archive in raw_rows(args.corpus,174,selected):
        i=row["index"];name=f"ThirteenE174P{i:04d}"
        require(i not in cases,"Duplicate predecessor")
        fields=data(archive)
        rec=json.loads(fields["case.json"]);raw=fields["FleetHelpers/"+name+".lean"]
        require(git(raw)==rec["lean_git_blob"] and git(fields["certificate.json"])==rec["raw_git_blob"],
                "Original witness hash mismatch")
        case=json.loads(fields["certificate.json"])
        require(case["n"]==12 and case["goal"]==174 and case["pair_cap"]==102
                and case["base"]==row["base"],"Unexpected model")
        info=build_stage(raw.decode(),name,folder,args.threshold,args.leaf_width)
        require(info["leaves"]==row["leaves"] and info["nodes"]==row["nodes"],"Changed certificate topology")
        (folder/(name+"Shape.lean")).write_text(shape(name,174,True))
        cases[i]=dict(info,index=i,listed=row["listed"],witness_git_blob=rec["raw_git_blob"],source_git_blob=rec["lean_git_blob"])
    expected=set(range(4974)) if args.complete else selected
    require(set(cases)==expected,"Source collection is incomplete")
    for name,text in group_sources([cases[i]["case"] for i in sorted(cases)],174,args.name,16).items():
        (folder/(name+".lean")).write_text(text)
    order=inventory(folder,args.name)
    packed=gzip.compress(order,compresslevel=9,mtime=0)
    (args.out/"dependency-order.tsv.gz").write_bytes(packed)
    report=dict(schema="ordered-sparse-predecessor-source-v1",cohort=args.name,kernel_complete=False,
        corpus_manifest_git_blob=git((args.corpus/"index.json").read_bytes()),
        source_modules=order.count(b"\n"),original_witness_leaves=sum(r["leaves"] for r in cases.values()),
        original_witness_nodes=sum(r["nodes"] for r in cases.values()),listed=sum(r["listed"] for r in cases.values()),
        dependency_order_sha256=hashlib.sha256(order).hexdigest(),parent_count=len(cases),
        standalone_threshold=args.threshold,leaf_block_width=args.leaf_width)
    (args.out/"source-manifest.json").write_text(json.dumps(report,indent=2)+"\n")
    (args.out/"by-parent.json.gz").write_bytes(gzip.compress(json.dumps([cases[i] for i in sorted(cases)],
        separators=(",",":")).encode(),mtime=0))
    print(json.dumps(report,sort_keys=True))


if __name__=="__main__":
    main()
