from pathlib import Path
import hashlib
import sys
p,dst=map(Path,sys.argv[1:])
if hashlib.sha256(p.read_bytes()).hexdigest()!="34bb8e47d97a0e0e73f2e085721b21a449beea0d61a0602d97e89489b6627c9c":
    raise ValueError("Unexpected original numeric kernel")
s=p.read_text().replace("GreenHitting","GreenAP256")
i=s.index("def edge (w : Nat)")
j=s.index("/-- A chunk",i)
s=s[:i]+"""def edge (w : Nat) : Option (List Nat) :=
  let a := w % 256
  let d := w / 256 + 1
  if a+16*d < 256 then some (ap a d 17) else none

structure HasEdges (f : Nat → Bool) : Prop where
  long : ∀ a d, 0 < d → a+16*d < 256 → ∃ x ∈ ap a d 17, f x = true

private theorem edge_positive {f : Nat → Bool} (h : HasEdges f) {w : Nat} {xs : List Nat}
    (he : edge w = some xs) : ∃ x ∈ xs, f x = true := by
  unfold edge at he
  dsimp only at he
  split at he
  · cases he
    exact h.long _ _ (by omega) (by assumption)
  · contradiction

"""+s[j:]
i=s.index("def initial : State")
j=s.index("theorem assume_ok",i)
s=s[:i]+"""def initial : State := ⟨[], 0⟩

def assumeRed (xs : List Nat) := xs.foldl red initial

theorem initial_ok (f : Nat → Bool) : initial.OK f :=
  ⟨by simp [initial], off_zero f⟩

"""+s[j:]
s=s.replace("cutVisit cuts 20 s data","cutVisit cuts 32 s data").replace("aux 20 s data","aux 32 s data")
dst.write_text(s+"\n#print axioms GreenAP256.refuteChunk\n")
