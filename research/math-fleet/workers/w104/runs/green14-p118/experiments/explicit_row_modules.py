"""Emit independent small row-geometry lemmas for each postorder state of an original board."""
import argparse
import json
from pathlib import Path
import re
from witness_trace import build
from make_probe_branch import literal_list


def emit(trace, case, out, chunk_size):
    original, explanations = build(trace, case)
    terms = [line for line in original.splitlines() if line.startswith("def t")]
    pins = trace["pins"]
    states = {}

    def visit(i, red, blue):
        if i in states:
            raise ValueError("non-tree input")
        states[i] = (red, blue)
        tag, *v = trace["nodes"][i]
        if tag == "branch":
            p, yes, no = v
            visit(yes, red | 1 << p, blue)
            visit(no, red, blue | 1 << p)
        elif tag == "singleton":
            visit(v[3], red | 1 << v[2], blue)

    reds = sum(1 << p for p in {p for p, v in pins if v})
    blues = sum(1 << p for p in {p for p, v in pins if not v})
    visit(trace["root"], reds, blues)
    assert len(states) == len(trace["nodes"]) == len(terms)
    modules = []
    for start in range(0, len(terms), chunk_size):
        name = "Rows" + str(case) + "B" + str(len(modules))
        parent = modules[-1] if modules else "IndependentRows"
        lines = ["import " + parent, "namespace Green14Direct.Local" + str(case),
                 "set_option maxRecDepth 6000", "set_option maxHeartbeats 0"]
        for i in range(start, min(start + chunk_size, len(terms))):
            red, blue = states[i]
            lines.append(f"def s{i} : RawMarks := ⟨{hex(red)},{hex(blue)}⟩")
            tag, *v = trace["nodes"][i]
            if tag == "branch":
                p, yes, no = v
                proof = f"branchRefutes s{i} {p} h{yes} h{no}"
            else:
                row = f"(boardRow {v[0]} {v[1]})"
                masks = re.findall(r"0x[0-9a-f]+", terms[i])
                assert len(masks) == 1
                hint = masks[0]
                if tag == "conflict":
                    proof = f"emptyRefutes s{i} {row} {hint} (by decide +kernel)"
                else:
                    proof = f"singleRefutes s{i} {row} {v[2]} {hint} (by decide +kernel) h{v[3]}"
            lines.append(f"theorem h{i} : Refutes s{i} := {proof}")
        if start + chunk_size >= len(terms):
            lines.append("def pins : List (Fin 218 × Bool) := " + literal_list(pins))
            lines.append(f"theorem completed : SolvedPins pins := originalRefutes pins h{trace['root']}")
            lines.append("#print axioms completed")
        lines.append("end Green14Direct.Local" + str(case))
        (out / (name + ".lean")).write_text("\n".join(lines) + "\n")
        modules.append(name)
    return {"original":case,"nodes":len(terms),"red_pair_explanations":explanations,"modules":modules}


if __name__ == "__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("trace",type=Path)
    ap.add_argument("case",type=int)
    ap.add_argument("output",type=Path)
    ap.add_argument("--chunk-size",type=int,default=32)
    options=ap.parse_args()
    print(json.dumps(emit(json.loads(options.trace.read_bytes()),options.case,
                          options.output,options.chunk_size)))
