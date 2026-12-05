"""Reconstruct the 6 GiB W108 submission from its checked baseline and trimmed LRAT.

Usage: python3 reproduce.py BASELINE.lean trim.lrat OUTPUT.lean
The baseline and the positive LRAT follow the worker sat/README.md recipe.
"""
import argparse
import hashlib
import re
from pathlib import Path

BASELINE_SHA = "a36cfa27b1ebd7eca63416da397ec80228b133f15637bba472d4d41c9fee4930"
LRAT_SHA = "101887ee98005aab167a76fec34d89c362975fed42f37ef66218007c50cd4f23"
OUTPUT_SHA = "39529efa31a2cf5a35442b0f466e950494dbf69361199c962060f5802401934c"

TABLE_SELECTOR = """private def T8.child (t : T8) (slot : Nat) : T8 :=
  match t with
  | .n a b c d e f g h =>
    match slot &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | _ => .z

private def T8.value (t : T8) (slot : Nat) : Nat :=
  match t with
  | .l a b c d e f g h =>
    match slot &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | _ => 0

private def T8.get9 (t : T8) (i : Nat) : Nat :=
  (((t.child (i >>> 9)).child (i >>> 6)).child (i >>> 3)).value i

"""

UNIT_PROPAGATION = """private def extendUnit (c s : Clause) : Option Clause :=
  let r := rem c s
  if r.1 = 0 ∧ r.2 = 0 then none
  else if r.2 = 0 ∧ r.1 &&& (r.1 - 1) = 0 then some (s.1 ||| r.1, s.2)
  else if r.1 = 0 ∧ r.2 &&& (r.2 - 1) = 0 then some (s.1, s.2 ||| r.2)
  else some s

private theorem extendUnit_sound (v : Nat → Bool) {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : OptOk v (extendUnit c s) := by
  have hr := rem_sound hc hs
  unfold extendUnit
  generalize he : rem c s = r at hr ⊢
  obtain ⟨p,n⟩ := r
  dsimp only
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact not_holds_empty _ hr
  · rename_i hnz
    split
    · rename_i h
      have hp0 : p ≠ 0 := fun hp => hnz ⟨hp,h.1⟩
      obtain ⟨i,hi⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hp0).mp h.2
      have hpi : p = pt i := by simpa [pt,Nat.shiftLeft_eq] using hi
      have heq : (p,n) = (pt i,0) := Prod.ext hpi h.1
      rw [hpi]
      exact extends_or_pos hs (pos_unit ((congrArg (Holds v) heq).mp hr))
    · split
      · rename_i h
        have hn0 : n ≠ 0 := fun hn => hnz ⟨h.1,hn⟩
        obtain ⟨i,hi⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn0).mp h.2
        have hni : n = pt i := by simpa [pt,Nat.shiftLeft_eq] using hi
        have heq : (p,n) = (0,pt i) := Prod.ext h.1 hni
        rw [hni]
        exact extends_or_neg hs (neg_unit ((congrArg (Holds v) heq).mp hr))
      · exact hs

"""


def read_verified(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected SHA-256 for {path}")
    return data.decode("utf-8")


def batches(certificate):
    start = count = hints_in_batch = 0
    for index, line in enumerate(certificate.splitlines()):
        fields = list(map(int, line.split()))
        separator = fields.index(0, 1)
        hint_count = len(fields) - separator - 2
        if count and hints_in_batch + hint_count > 160:
            yield start, count
            start, count, hints_in_batch = index, 0, 0
        count += 1
        hints_in_batch += hint_count
    if count:
        yield start, count


def build(baseline, certificate):
    start = baseline.index("private def extendUnit")
    end = baseline.index("private theorem swapped_extends", start)
    source = baseline[:start] + UNIT_PROPAGATION + baseline[end:]
    source = source.replace("private def c3 : Nat", TABLE_SELECTOR + "private def c3 : Nat", 1)
    for table in ["originalTable", "learnedTable", "hintTable"]:
        source = source.replace(f"{table}.get 9", f"{table}.get9")
    for name in ["originalTable", "learnedTable", "hintTable", "original", "learned", "hints"]:
        source, changes = re.subn(r"private def " + name + r"(?=\s)", f"private noncomputable def {name}", source)
        if changes != 1:
            raise ValueError(f"Unexpected number of declarations named {name}")
    source = source.replace("private abbrev batch", "private noncomputable abbrev batch", 1)

    start = source.index("set_option maxRecDepth 10000 in\nset_option maxHeartbeats 8000000 in\nprivate theorem row0")
    end = source.index("private theorem core_false", start)
    source = source[:start] + "set_option maxRecDepth 20000 in\nset_option maxHeartbeats 64000000 in\n" + source[end:]
    start = source.index("  have s0 := step ")
    end = source.index("  have hz :", start)
    steps = []
    previous = "start"
    grouped = list(batches(certificate))
    if len(grouped) != 411 or sum(count for _, count in grouped) != 3600:
        raise ValueError("Unexpected certificate shape")
    for index, count in grouped:
        steps.append(f"  have row{index} : batch {count} {index} = true := by decide +kernel")
        steps.append(f"  have s{index} := step {count} {index} {previous} row{index}")
        previous = f"s{index}"
    steps.append(f"  have he := {previous} 3599 (by decide)")
    return source[:start] + "\n".join(steps) + "\n" + source[end:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = build(read_verified(args.baseline, BASELINE_SHA),
                   read_verified(args.certificate, LRAT_SHA)).encode("utf-8")
    if len(result) != 421113 or hashlib.sha256(result).hexdigest() != OUTPUT_SHA:
        raise ValueError("Reconstruction did not match the accepted source")
    args.output.write_bytes(result)
    print(OUTPUT_SHA, args.output)


if __name__ == "__main__":
    main()
