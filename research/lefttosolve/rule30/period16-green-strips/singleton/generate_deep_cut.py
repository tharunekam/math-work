"""Generate a directed proof chain binding the two silent-cut words to the singleton orbit."""
from pathlib import Path
import argparse
import json

WIDTH, START, PERIOD = 53562, 71609, 16
MASK = (1 << WIDTH) - 1
def tick(x):
    return ((x << 2) ^ ((x << 1) | x)) & MASK

def generate(out, chunk):
    assert 1 <= chunk <= 71609
    out.mkdir(parents=True, exist_ok=True)
    sources = []
    age, state = 0, 1
    while age < START:
        prev = age
        delta = min(chunk, START - age)
        for _ in range(delta):
            state = tick(state)
        age += delta
        stem = f"DeepCut{age:05d}"
        parent = f"DeepCut{prev:05d}" if prev else "DeepRun"
        previous = f"row{prev}" if prev else "1"
        binding = (f"rw [show {age}={prev}+{delta} by decide,run_add,reach{prev},advance{age}]"
                   if prev else f"exact advance{age}")
        source = f"""prelude\nimport {parent}

namespace Rule30DeepCut
open Rule30DeepRun
def row{age} : Nat := {hex(state)}

set_option maxRecDepth 200000 in
theorem advance{age} : run {WIDTH} {previous} {delta} = row{age} := by decide +kernel

theorem reach{age} : run {WIDTH} 1 {age} = row{age} := by
  {binding}

end Rule30DeepCut
"""
        (out / (stem + ".lean")).write_text(source)
        sources.append(stem)

    samples = {53450: 0, 53451: 0}
    for i in range(PERIOD):
        for j in samples:
            samples[j] |= ((state >> j) & 1) << i
        state = tick(state)
    assert samples == {53450:36966,53451:64309}
    header=f"""import {sources[-1]}
import LeftSeed

namespace Rule30DeepCut
open Rule30LeftSeed

private theorem runs_agree (w seed n : Nat) : Rule30DeepRun.run w seed n = run w seed n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => Rule30Packed.next z % 2^w) ih

theorem true_row : run {WIDTH} 1 {START} = row{START} :=
  (runs_agree _ _ _).symm.trans reach{START}

set_option maxRecDepth 200000 in
theorem loop : run {WIDTH} row{START} {PERIOD} = row{START} := by decide +kernel

set_option maxRecDepth 200000 in
theorem first : ∀ i : Fin 16, (run {WIDTH} row{START} i.val).testBit 0=true := by decide +kernel

"""
    for j, word, absolute in [(53450,36966,52512),(53451,64309,27638)]:
        header+=f"""set_option maxRecDepth 200000 in
theorem sample{j} : ∀ i : Fin 16, (run {WIDTH} row{START} i.val).testBit {j} =
    ({word}:Nat).testBit i.val := by decide +kernel

private theorem align{j} : ∀ i : Fin 16, ({word}:Nat).testBit i.val =
    ({absolute}:Nat).testBit (({START}+i.val)%16) := by decide +kernel

theorem true_{j} (n : Nat) :
    physical 1 ({START}+n) (({j}:Int)-(({START}+n:Nat):Int)) =
    ({absolute}:Nat).testBit (({START}+n)%16) := by
  have cyc : run {WIDTH} (run {WIDTH} 1 {START}) 16 = run {WIDTH} 1 {START} := by
    rw [true_row]; exact loop
  have smp : ∀ i : Fin 16, (run {WIDTH} (run {WIDTH} 1 {START}) i.val).testBit {j} =
      ({word}:Nat).testBit i.val := by rw [true_row]; exact sample{j}
  have actual := repeat_trace_after {WIDTH} 1 {j} {START} 16 {word} (by decide) (by decide) cyc smp n
  have h:=align{j} ⟨n%16,Nat.mod_lt n (by decide)⟩
  have fix : ({START}+(n%16))%16=({START}+n)%16 := by omega
  exact actual.trans (h.trans (congrArg (({absolute}:Nat).testBit) fix))

"""
    header+="end Rule30DeepCut\n#print axioms Rule30DeepCut.true_53450\n#print axioms Rule30DeepCut.true_53451\n"
    (out/"DeepCutResult.lean").write_text(header)
    return sources+["DeepCutResult"]

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("out",type=Path)
    ap.add_argument("--chunk",type=int,default=256)
    args=ap.parse_args()
    print(json.dumps(generate(args.out,args.chunk)))
