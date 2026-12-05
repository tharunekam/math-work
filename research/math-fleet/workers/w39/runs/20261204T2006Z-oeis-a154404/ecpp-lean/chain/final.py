#!/usr/bin/env python3
"""Authenticate every upstream module and kernel-check the registered witness at the exact N."""
import os,sys
from pathlib import Path
from common import *
import gen

def main():
    packet,shared,shards,out=map(lambda x:Path(x).resolve(),sys.argv[1:5]); out.mkdir(parents=True,exist_ok=True)
    data=rows(packet/"affine-6286.json"); assignments=plan(data); key=core_id(packet)
    base=base_modules(shared,key,all_modules=True); checked={}; total_inv=0
    for slot,assigned in enumerate(assignments):
        root=shards/str(slot); top=read(root/"shard.json")
        if not(top.get("complete") and top["run"]==os.environ["GITHUB_RUN_ID"] and top["head"]==os.environ["GITHUB_SHA"] and top["shard"]==slot and top["core"]==key and top["chosen"]==assigned and top["completed"]==assigned): raise ValueError("wrong/partial shard")
        for i in assigned:
            row=data[i-1]; expected=row_specs(row); rd=root/f"row{i:03d}"; info=read(rd/"row.json")
            gs=rd/"sources"/"generation.json"; gg=read(gs)
            recipe=digest(Path(gen.__file__)); q=int(row["q"]); ops=q.bit_length()+q.bit_count()-3
            if i in checked or info.get("complete") is not True or info["row"]!=i or info["core"]!=key or info["row_hash"]!=row_signature(row) or info["generator_sha256"]!=recipe or info["generation_sha256"]!=digest(gs) or info["inverse_checks"]!=ops or info["proof"]!=expected[-1][0]: raise ValueError("bad row capsule")
            if set(gg["files"])!={m+".lean" for m,_,_ in expected}: raise ValueError("source set mismatch")
            built=dict(base)
            for m,names,deps in expected:
                src=module_path(rd/"sources",m,".lean")
                if digest(src)!=gg["files"][m+".lean"]["sha256"]: raise ValueError("generated source differs")
                built[m]=install_checked(rd/"bin",m,src,names,sig(key,*(built[d] for d in deps)))
            checked[i]=built[expected[-1][0]]["olean_sha256"];total_inv+=ops
    if set(checked)!=set(range(2,208)): raise ValueError("incomplete middle chain")
    source="import HeadProof\nimport Terminal208\nimport RegisteredTarget\n"+"".join(f"import R{i:03d}Proof\n" for i in range(2,208))
    source+="\nnamespace W39Chain\nset_option maxRecDepth 20000 in\nset_option maxHeartbeats 5000000 in\ntheorem subject_prime : W39Registered.subject.Prime := by\n"
    source+="  have h208 := W39ECPPTerminal.row208_prime\n"
    for i in range(207,1,-1): source+=f"  have h{i:03d} := W39R{i:03d}.row_prime h{i+1:03d}\n"
    source+="  exact W39HardRow.head_prime h002\n\ntheorem actual_registered_positive : 0 < OMA.S_oeis_a154404.a W39Registered.actualTarget :=\n  W39Registered.registered_positive_of_prime subject_prime\n\n#print axioms subject_prime\n#print axioms actual_registered_positive\nend W39Chain\n"
    f=out/"WholeChain.lean";f.write_text(source)
    record=compile_module("WholeChain",f,out/"bin",["W39Chain.subject_prime","W39Chain.actual_registered_positive"],sha((key+"|"+"|".join(checked[i] for i in sorted(checked))).encode()),False,300)
    write_json(out/"registered.json",{"run":os.environ["GITHUB_RUN_ID"],"head":os.environ["GITHUB_SHA"],"rows":208,"middle_implications":206,"middle_inverse_checks":total_inv,"residual_decimal":data[0]["n"],"fibonacci_index":8519,"catalan_index":7,"theorem":"W39Chain.actual_registered_positive","scope":"One exact registered target only","source_sha256":digest(f),"module":record,"middle_oleans":checked})
    print("REGISTERED_TARGET_KERNEL_PASS",record["axioms"],flush=True)
if __name__=="__main__": main()
