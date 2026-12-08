"""Extract the finite computation from the factor-witness candidate for Lean 4.33.1.

python numeric_replay.py proof-factor.lean PLANS OUTPUT.lean
lean -j1 -DElab.async=false OUTPUT.lean

The normal run checks all three Boolean results. With --kernel the output instead
contains the 1145 individual Boolean/equality proof obligations from the candidate
and the small-exponent check. This file has no dependency on the OMA registry or
Mathlib, and its result only describes the numerical part of the proof.
"""
import argparse
import gzip
import json
import re
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("candidate", type=Path)
parser.add_argument("plans", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--kernel", action="store_true")
args = parser.parse_args()
candidate = args.candidate.read_text()
wanted = set("""
State huge scale State.budget State.needNum State.needDen scan scanLimit exponentLimit
dyadicIndex dyadicFloor parentIndex parentFloor removeCost Choice Choice.value Choice.rest
Choice.child cutoff choiceRange choiceValid ceilDiv chargeNum chargeDen roundedCharge
smallPureExponents smallPureCheck roundedPureTail roundedPureFinite roundedPure linearMinimum
linearLower linearIncrement linearRounded checkPlan leafOKLinearDirect collectValidChildren
forceChildNat forceChildTokens forceChildState forceChildStates eagerChildrenWith truncatedDivisors
abundanceFloor choiceActiveAt childrenCombinedFast
""".split())
lines = candidate.splitlines()
out = ["""module
prelude
import Init.Data.List.Basic
import Init.Data.List.Impl
public meta import Init.Data.List.Impl
import Init.Data.List.Nat.Basic
import Init.Data.Nat.Bitwise
import Init.Data.List.Range
import Init.Data.ToString
import Init.Data.Repr
import Init.Omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace FleetCertificate
"""]
for i, line in enumerate(lines):
    definition = re.match(r"(?:def|structure) ([\w.]+)\b", line)
    if not definition or definition[1] not in wanted:
        continue
    wanted.remove(definition[1])
    end = i + 1
    while end < len(lines) and lines[end].startswith(" "):
        end += 1
    code = "\n".join(lines[i:end]).replace("ℕ", "Nat").replace("Type*", "Type")
    code = code.replace("s.tokens.prod", "s.tokens.foldr (· * ·) 1")
    code = code.replace("(c.rest s).prod", "(c.rest s).foldr (· * ·) 1")
    out.append(code.replace("  deriving DecidableEq, Repr", "  deriving DecidableEq" if args.kernel else ""))
assert not wanted, wanted
proper = next(line for line in lines if line.startswith("def properFactor ("))
out += ["end FleetCertificate", "namespace W20CompositeOracle", proper.replace("ℕ", "Nat"),
        "end W20CompositeOracle"]
start = candidate.index("namespace Force127Oracle")
end = candidate.index("theorem isComposite_sound", start)
out += [candidate[start:end].replace("ℕ", "Nat"), "end Force127Oracle",
        "open FleetCertificate Force127Oracle",
        "def next := eagerChildrenWith (childrenCombinedFast isComposite)",
        "def leaf := leafOKLinearDirect isComposite"]
if args.kernel:
    out.append("example : smallPureCheck isComposite = true := by decide +kernel")
    pattern = (r"private def (s[ab]\d+) : State := (⟨[^\n]+⟩)\s+set_option maxRecDepth 8192 in"
               r"\s+set_option maxHeartbeats 2000000 in\s+private theorem [^\n]+\n\s+"
               r"(plan|step) (.*?) \(by decide \+kernel\)")
    obligations = re.findall(pattern, candidate)
    assert len(obligations) == 1145
    for name, state, tag, arguments in obligations:
        first, second = arguments.split(" ", 1)
        condition = (f"checkPlan leaf leaf next {first} [{second}] = true"
                     if tag == "plan" else f"next {name} = some {second}")
        out.extend((f"private def {name} : State := {state}", f"example : {condition} := by decide +kernel"))
else:
    out.append("#eval smallPureCheck isComposite")
    for label in ("with107", "no107"):
        packet = json.loads(gzip.decompress((args.plans / f"{label}.plan.json.gz").read_bytes()))
        rows = packet["states"]
        ops = [0 if row["kids"] is None else 2 + len(row["kids"]) for row in rows]
        assert max(ops) < 32
        words = [str(sum(op << (5 * i) for i, op in enumerate(ops[k:k+32])))
                 for k in range(0, len(ops), 32)]
        tokens, exponent, lower = rows[0]["s"]
        state = "⟨[" + ",".join(map(str, tokens)) + f"],{exponent},{lower}⟩"
        out.append(f"def code{label} : List Nat := ([" + ",".join(words) +
                   "] : List Nat).flatMap (fun word => (List.range 32).map (fun i => (word >>> (5*i)) % 32))")
        out.append(f"#eval checkPlan leaf leaf next (code{label}.take {len(ops)}) [{state}]")
args.output.write_text("\n\n".join(out) + "\n")
