"""Check exact integer dual inequalities and emit Lean cases for the anchor bound."""
import argparse
import hashlib
import json
from pathlib import Path
from verify_fiber import initial


def lean_list(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


PROLOGUE = """import FastCover

/-! Conditional interval bound using W128's weighted-window checker. Each row
is an original four-term progression. Split indices and integer weights encode
the certificate; validity follows from the kernel evaluations at the leaves. -/

namespace Erdos142Interval90.Anchor

open FourTermInterval FourTermInterval.AffineCover

private def Bound (yes no : List Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →
  (∀ i ∈ yes, s i = true) → (∀ i ∈ no, s i = false) → count s 0 90 ≤ 40

private theorem four_sound : BankSound [(4,3)] := by
  intro w b hw s h
  have eq : (w,b) = (4,3) := by simpa using hw
  rcases Prod.mk.inj eq with ⟨rfl, rfl⟩
  exact upper_of_search (by decide +kernel) h

private theorem validated {yes no : List Nat} (t : Certificate)
    (ok : fastCheck 90 40 [(4,3)] t yes no = true) : Bound yes no := by
  intro s hf hy hn
  exact sound four_sound hf t yes no hy hn ((fastCheck_eq _ _ _ _ _ _).symm.trans ok)

private theorem split_bound {yes no : List Nat} (i : Nat)
    (on : Bound (i::yes) no) (off : Bound yes (i::no)) : Bound yes no := by
  intro s hf hy hn
  cases e : s i with
  | true => exact on s hf (by simpa [e] using hy) hn
  | false => exact off s hf hy (by simpa [e] using hn)

set_option maxHeartbeats 0
set_option maxRecDepth 32768
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--reverse", action="store_true")
    args = parser.parse_args()
    even, _, _ = initial(args.reverse)
    anchors = [2*i for i in range(45) if even >> i & 1]
    windows = [(a,d) for d in range(1,30) for a in range(90-3*d)]
    assert len(windows) == 1305
    body = []
    nodes = leaves = 0

    def build(tree, yes, no):
        nonlocal nodes, leaves
        assert len(set(yes+no)) == len(yes+no)
        idx = nodes
        nodes += 1
        if tree[0] == "s":
            _, i, left, right = tree
            assert 0 <= i < 90 and i not in yes + no
            on, off = build(left, [i]+yes, no), build(right, yes, [i]+no)
            proof = f"split_bound {i} {on} {off}"
        else:
            if tree[0] == "c":
                den, terms = 0, [(tree[1], 1)]
            else:
                assert tree[0] == "l"
                _, den, terms = tree
                assert den > 0
            coeff = [0]*90
            cost, rows = 0, []
            for loc, weight in terms:
                assert 0 <= loc < len(windows) and weight > 0
                a, d = windows[loc]
                for j in range(4):
                    coeff[a+j*d] += weight
                cost += 3*weight
                rows.append(f"⟨{a}, {d}, 4, 3, {weight}⟩")
            slack = sum(max(den-k, 0) for i,k in enumerate(coeff) if i not in no)
            bonus = sum(max(coeff[i]-den, 0) for i in yes)
            assert cost + slack < den*41 + bonus
            leaves += 1
            body.append(f"private def dual{idx} : Certificate := .dual {den} [\n  " +
                        ",\n  ".join(rows) + "]\n")
            proof = f"validated dual{idx} (by decide +kernel)"
        body.append(f"private theorem case{idx} : Bound {lean_list(yes)} {lean_list(no)} :=\n  {proof}\n")
        return f"case{idx}"

    cert = args.certificate.read_bytes()
    name = build(json.loads(cert), anchors, [])
    final = f"""/-- Every progression-free selector containing these twenty even positions
has at most forty selected positions amongst all ninety. -/
theorem witness_core_upper (s : Nat → Bool) (h : Free s 90)
    (anchors : ∀ i ∈ {lean_list(anchors)}, s i = true) : count s 0 90 ≤ 40 :=
  {name} s h anchors (by simp)

#print axioms witness_core_upper

end Erdos142Interval90.Anchor
"""
    data = (PROLOGUE + "\n" + "\n".join(body) + "\n" + final).encode()
    args.lean.write_bytes(data)
    print(json.dumps({"anchors_0_based": anchors, "remaining_positions": 90-len(anchors),
                      "nodes": nodes, "leaves": leaves, "upper_bound": 40,
                      "lean_bytes": len(data), "lean_sha256": hashlib.sha256(data).hexdigest(),
                      "input_sha256": hashlib.sha256(cert).hexdigest(),
                      "integer_leaf_replay": "passed"}, indent=2))


if __name__ == "__main__":
    main()
