"""Build the force127 direct-state proof and its standalone numerical pilot.

python direct_plan.py proof-factor.lean PLANS OUTPUT.lean
python direct_plan.py proof-factor.lean PLANS OUTPUT.lean --core NumericReplay.lean --pilot 1
"""
import argparse
from collections import Counter
from functools import cache
import gzip
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("candidate", type=Path)
parser.add_argument("plans", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--core", type=Path)
parser.add_argument("--pilot", type=int)
parser.add_argument("--chunk", type=int, default=12)
args = parser.parse_args()
candidate = args.candidate.read_text()
labels = ("with107", "no107")
trees = {label: json.loads(gzip.decompress((args.plans / f"{label}.plan.json.gz").read_bytes()))["states"]
         for label in labels}
counts = Counter(t for tree in trees.values() for row in tree for t in row["s"][0])
alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"


def short(i):
    if i < len(alphabet):
        return alphabet[i]
    return short(i // len(alphabet) - 1) + alphabet[i % len(alphabet)]


alias = {value: min((str(value), "z" + short(i)), key=len) for i, (value, _) in enumerate(counts.most_common())}
if args.core:
    prefix = args.core.read_text().split("#eval smallPureCheck")[0]
    prefix = prefix.replace("  lower : Nat\n", "  lower : Nat\n  deriving DecidableEq\n", 1)
    prefix += """
namespace DirectForest
inductive Accepted : State → Prop where
  | terminal (s : State) (h : leaf s = true) : Accepted s
  | branch (s : State) (cs : List State) (h : next s = some cs)
      (covered : ∀ t ∈ cs, Accepted t) : Accepted s
private abbrev Safe := Accepted
"""
else:
    prefix = candidate.split("private def sb1 : State")[0]
    prefix = prefix[:prefix.index("private theorem plan (code")]
    prefix += """
private abbrev Safe (s : State) := ¬ Counterexample s
"""
out = [prefix, """
private def S (ps : List Nat) (v : Nat) : State := ⟨ps, v, ps.headD 0 + 1⟩
private abbrev Every (xs : List State) := ∀ s ∈ xs, Safe s
private theorem Z : Every [] := by simp [Every]
private theorem C {s : State} {ss : List State} (h : Safe s) (rest : Every ss) : Every (s :: ss) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact rest t ht
private theorem L (ps : List Nat) (v : Nat)
    (check : leaf (S ps v) = true := by decide +kernel) : Safe (S ps v) :=
""", "  Accepted.terminal _ check\n" if args.core else "  leafSound _ check\n",
"""private theorem R (s : State) {cs : List State} (covered : Every cs)
    (check : next s = some cs := by decide +kernel) : Safe s := by
""", "  exact Accepted.branch _ _ check covered\n" if args.core else """  intro bad
  obtain ⟨t, hm, counterexample⟩ := nextSound s cs check bad
  exact covered t hm counterexample
""", """private abbrev B (ps : List Nat) (v : Nat) {cs : List State} (covered : Every cs)
    (check : next (S ps v) = some cs := by decide +kernel) : Safe (S ps v) :=
  R _ covered check
"""]
for value, name in alias.items():
    if name != str(value):
        out.append(f"private abbrev {name} : Nat := {value}\n")

for label in labels:
    tag = "a" if label == "no107" else "b"
    if args.pilot is not None and label != "with107":
        continue
    rows = trees[label]

    @cache
    def size(i):
        return 1 + sum(size(j) for j in (rows[i]["kids"] or []))

    def args_at(i):
        tokens, exponent, lower = rows[i]["s"]
        if i:
            assert lower == tokens[0] + 1
        return "[" + ",".join(alias[q] for q in tokens) + f"] {exponent}"

    def start_state(i):
        if i:
            return "S " + args_at(i)
        tokens, exponent, lower = rows[i]["s"]
        return "⟨[" + ",".join(map(str, tokens)) + f"],{exponent},{lower}⟩"

    def expr(i, head):
        if i != head and size(i) > args.chunk:
            return f"h{tag}{i}"
        kids = rows[i]["kids"]
        if kids is None:
            return f"(L {args_at(i)})"
        tail = "Z"
        for child in reversed(kids):
            tail = f"(C {expr(child, head)} {tail})"
        if i == 0:
            return f"(R ({start_state(0)}) {tail})"
        return f"(B {args_at(i)} {tail})"

    root = args.pilot if args.pilot is not None else 0

    def emit(i):
        for j in rows[i]["kids"] or []:
            if size(j) > args.chunk:
                emit(j)
        out.append(f"\nset_option maxHeartbeats 2000000 in\nset_option maxRecDepth 8192 in\nprivate theorem h{tag}{i} : Safe ({start_state(i)}) :=\n  {expr(i, i)}\n")

    emit(root)
    if args.pilot is None:
        out.append(f"theorem {label} : Safe ({start_state(0)}) := h{tag}0\n")
    elif args.core:
        out.append(f"#print axioms h{tag}{root}\n")
if args.core:
    out.append("end DirectForest\n")
else:
    suffix = candidate[candidate.index("end Force127\n\n/-! The support witness"):]
    out += [suffix]
    out[0] = out[0].replace("The two initial states, their terminal", "The two initial states, their direct-state terminal")
args.output.write_text("".join(out))
print(args.output, args.output.stat().st_size)
