"""Generate a compact complete Lean certificate for one root branch of original case 1146."""
import hashlib
import json
from pathlib import Path
import sys

packet=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(packet/"upstream"))
from packed import N,pack,propagate

def literal_list(pins):
    return "[" + ",".join(f"({p},{str(v).lower()})" for p,v in pins)+"]"

def main(trace, output):
    item=json.loads(trace.read_bytes())
    pins=[tuple(x) for x in item["initial_pins"]]
    stages=item["minimized_stages"]
    name="ProbeRed86"
    code=["import FailedLiterals","namespace Green14Packed.Sweep.Iteration."+name,
          "set_option maxHeartbeats 0","set_option maxRecDepth 30000",
          "def base0 : List (Fin 218 × Bool) := "+literal_list(pins)]
    proof_steps=[]
    for i,stage in enumerate(stages):
        w=len(stage);full=(1<<w)-1
        red=[0]*N;blue=[0]*N
        for p,v in pins:(red if v else blue)[p]=full
        for lane,(p,v) in enumerate(stage):(blue if v else red)[p]|=1<<lane
        r,b=pack(red,w),pack(blue,w)
        alive,_,_,fuel=propagate(w,r,b)
        assert not alive and fuel==item["rounds"][i]
        code.extend([f"def forced{i} : List (Fin 218 × Bool) := "+literal_list(stage),
                     f"def base{i+1} := forced{i} ++ base{i}",
                     f"def red{i} : Nat := {hex(r)}",f"def blue{i} : Nat := {hex(b)}"])
        proof_steps.append(f"theorem closed{i} : SolvedPins base{i} := closeAfterProbes {w} {fuel} base{i} forced{i} red{i} blue{i} (by decide +kernel) (by decide +kernel) closed{i+1}")
        pins=stage+pins
    p=item["selected_contradiction"];count=len(stages)
    code.extend([f"theorem closed{count} : SolvedPins base{count} := by",
                 "  intro c _ _ agrees",
                 f"  have red : c {p} = true := agrees ({p},true) (by decide +kernel)",
                 f"  have blue : c {p} = false := agrees ({p},false) (by decide +kernel)",
                 "  rw [red] at blue","  contradiction"])
    code.extend(reversed(proof_steps))
    code.extend(["#print axioms closed0","end Green14Packed.Sweep.Iteration."+name])
    source="\n".join(code)+"\n"
    (output/(name+".lean")).write_text(source)
    result={"original_residual":item["residual"],"extra_red_pin":item["extra_red"],
            "forced_points":sum(map(len,stages))-2,"pooled_checks":len(stages),
            "split_points":0,"proof_sha256":hashlib.sha256(source.encode()).hexdigest(),"bytes":len(source.encode())}
    (output/(name+".geometry.json")).write_text(json.dumps(result,indent=2)+"\n")
    print(result,flush=True)

if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
