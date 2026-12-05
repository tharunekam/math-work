import Init

namespace W51.SignCalibration

def age (k : Nat) : Nat :=
  if k=0 then 1 else if k=1 then 3 else if k=2 then 4 else if k=3 then 6
  else if k=4 then 7 else if k=5 then 9 else if k=6 then 15 else if k=7 then 16 else 18

def mirrorAge (m : Nat) : Nat :=
  if m%2 ≠ 0 then 1 else if m%4 ≠ 0 then 3 else if m%8 ≠ 0 then 4
  else if m%16 ≠ 0 then 6 else if m%32 ≠ 0 then 7 else if m%64 ≠ 0 then 9
  else if m%128 ≠ 0 then 15 else if m%256 ≠ 0 then 16 else 18

theorem large_cutoff (v b : Nat) : mirrorAge (256*b) = age (8+v) := by
  have lhs : mirrorAge (256*b)=18 := by
    unfold mirrorAge
    repeat (rw [if_neg (by omega)])
  have rhs : age (8+v)=18 := by
    unfold age
    repeat (rw [if_neg (by omega)])
  exact lhs.trans rhs.symm

theorem dispatch (s : Nat → Int → Bool) (readsWest : (Nat → Bool) → Bool)
    (eastern : ∀ d : Nat, readsWest (fun r => s (d+r) (d:Int))=false)
    (western : ∀ d : Nat, 0<d → readsWest (fun r => s (d+r) (-(d:Int)))=true)
    (z : Int) : readsWest (fun r => s (z.natAbs+r) z) = decide (z<0) := by
  cases z with
  | ofNat d =>
    change readsWest (fun r => s (d+r) (d:Int)) = decide ((d:Int)<0)
    rw [decide_eq_false (by omega : ¬(d:Int)<0)]
    exact eastern d
  | negSucc d =>
    change readsWest (fun r => s (d+1+r) (-((d+1:Nat):Int))) =
      decide (Int.negSucc d<0)
    rw [decide_eq_true (by omega : Int.negSucc d<0)]
    exact western (d+1) (by omega)

theorem exterior_argument (t n : Nat) (h : t<n) : (t:Int)<Int.ofNat n := by
  change (t:Int)<(n:Int)
  omega

#print axioms large_cutoff
#print axioms dispatch
#print axioms exterior_argument
end W51.SignCalibration
