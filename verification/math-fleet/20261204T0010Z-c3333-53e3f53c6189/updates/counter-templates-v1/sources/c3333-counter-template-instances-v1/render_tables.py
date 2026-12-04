"""Render the two abstract gate lists from the frozen topology, retaining input positions."""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEMPLATES = HERE.parent / "c3333-counter-template-certificate-v1/templates.json"
TEMPLATE_SHA = "76fa90cd4b044918abb84102257a80c12ffc3bc1c607425a2fb19e22113ef6d8"
BEGIN = "/- BEGIN FROZEN TEMPLATE DATA -/"
END = "/- END FROZEN TEMPLATE DATA -/"


def render():
    raw = TEMPLATES.read_bytes()
    if hashlib.sha256(raw).hexdigest() != TEMPLATE_SHA:
        raise ValueError("Unexpected template source.")
    rows = [BEGIN]
    for family, template in json.loads(raw).items():
        size = template["arity"]
        def wire_id(ref):
            if ref < 0:
                return -ref
            if ref == 0:
                raise ValueError("The serialized topology uses one-based auxiliary references.")
            return size + ref

        rows += ["", f"def {family}Boundary : List (Signed ℕ) :=",
                 f"  (List.range {size}).map (fun i => wire (i + 1))", "",
                 f"def {family}Ledger : List (ℕ × Gate ℕ) := ["]
        for i, (level, *inputs) in enumerate(template["gates"]):
            kind = {2:"half", 3:"full"}[len(inputs)]
            refs = inputs + [2*i+1, 2*i+2]
            cells = " ".join(f"(wire {wire_id(x)})" for x in refs)
            comma = "," if i+1 < len(template["gates"]) else ""
            rows.append(f"  ({2**level}, .{kind} {cells}){comma}")
        rows += ["]", "", f"def {family}Terminal : List (Signed ℕ) :="]
        terminal = [f"copies [wire {wire_id(ref)}] {2**i}" for i, ref in enumerate(template["outputs"])]
        rows += ["  " + " ++\n  ".join(terminal)]
    return "\n".join(rows + ["", END])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true")
    args = parser.parse_args()
    result = render()
    if args.print:
        print(result)
    else:
        source = (HERE / "CounterTemplateInstances35Review.lean").read_text()
        start, stop = source.index(BEGIN), source.index(END) + len(END)
        if source[start:stop] != result:
            raise ValueError("The Lean table definitions differ from the saved template data.")
        print("Both generated gate ledgers and both boundary/terminal lists match.")
