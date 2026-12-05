"""Regenerate bounded original-CNF Lean proof modules for a named six-, seven-, or eight-red exclusion."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("packet",type=Path)
    parser.add_argument("name",choices=["SixRed","SevenRed","EightRed"])
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    packet=args.packet.resolve()
    reductions=packet.parents[1]
    if args.name=="EightRed":
        row=json.loads((packet/"receipt.json").read_bytes())
        cells=row["source_guard"]
        expected=row["producer_and_replay"]["checked"]
        digest=row["tape_sha256"]
        path=packet/"certificate.u16"
    elif args.name=="SevenRed":
        data=json.loads((packet/"seven-and-pure-windows.json").read_bytes())
        row=next(proof for proof in data["checks"] if proof["name"]=="original-seven")
        cells=row["guard"]
        expected=row["full_replay"]
        digest=row["raw_sha256"]
        path=packet/"original-seven.u16"
    else:
        row=json.loads((packet/"original-six.json").read_bytes())
        cells=row["source_guard"]
        expected=row["source_replay"]["replay"]
        digest=row["source_replay"]["sha"]
        path=packet/"original-six.u16"
    raw=path.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==digest
    receipt={"id":args.name,"guard":cells,"checked":expected,"raw_sha256":digest,
             "formula_sha256":"0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"}
    generate_file=reductions/"lean"/"exact87"/"generate.py"
    generate=runpy.run_path(str(generate_file))["generate"]
    result=generate(args.name,receipt,raw,args.output)
    namespace="W117ExactGuard"+args.name
    final=result["modules"][-1]
    specialized="W117Strengthened"+args.name
    source=(f"import {final}\n\nnamespace {namespace}\n"
            "theorem red_excluded (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)\n"
            "    (hr : ∀ x ∈ reds, f x = true) : False :=\n"
            "  original f hf hr (by simp [blues])\n"
            f"end {namespace}\n#print axioms {namespace}.red_excluded\n")
    if args.name=="SixRed":
        extra=""
        for label,positive in [("seven",[111,171,204,230,249,255,262]),("eight",[111,123,171,204,230,249,255,262])]:
            cells_lean="["+ ",".join(str(x-1) for x in positive)+"]"
            extra+=(f"private theorem included_{label} : reds.all (fun x => decide (x ∈ ({cells_lean} : List Nat))) = true := by decide +kernel\n"
                    f"theorem {label}_red_excluded (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)\n"
                    f"    (hr : ∀ x ∈ ({cells_lean} : List Nat), f x = true) : False := by\n"
                    f"  apply red_excluded f hf\n"
                    f"  intro x hx\n"
                    f"  exact hr x (of_decide_eq_true (List.all_eq_true.mp included_{label} x hx))\n")
        source=source.replace(f"end {namespace}\n",extra+f"end {namespace}\n")
        source+=f"#print axioms {namespace}.seven_red_excluded\n#print axioms {namespace}.eight_red_excluded\n"
    (args.output/(specialized+".lean")).write_text(source)
    result["modules"].append(specialized)
    result["source_files"][specialized]=hashlib.sha256(source.encode()).hexdigest()
    (args.output/"source-manifest.json").write_text(json.dumps(result,indent=2)+"\n")
    print(args.name,result["independently_checked_nodes"],result["cuts"],len(result["modules"]),flush=True)
if __name__=="__main__":main()
