import HexagonBareComplete
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

namespace Erdos132.HexagonBareGeometry
open Erdos132.BareHexagon Finset

def value {K : Type*} [Field K] (s : Signed) : K := (s.pos : K)-s.neg

@[simp] private theorem natural_value {K : Type*} [Field K] (n : ℕ) :
    (value (natural n):K)=(n:K) := by simp [value,natural]

@[simp] private theorem plus_value {K : Type*} [Field K] (s t : Signed) :
    (value (plus s t):K)=value s+value t := by
  simp only [value,plus,Nat.cast_add]
  ring
@[simp] private theorem difference_value {K : Type*} [Field K] (s t : Signed) :
    (value (difference s t):K)=value s-value t := by
  simp only [value,difference,Nat.cast_add]
  ring
@[simp] private theorem times_value {K : Type*} [Field K] (s t : Signed) :
    (value (times s t):K)=value s*value t := by
  simp only [value,times,Nat.cast_add,Nat.cast_mul]
  ring
@[simp] private theorem square_value {K : Type*} [Field K] (s : Signed) :
    (value (square s):K)=value s^2 := by simp [square,pow_two]

private theorem value_ne_zero {K : Type*} [Field K] [CharZero K] (s : Signed)
    (checked : unequal s=true) : (value s:K)≠0 := by
  intro z
  have eq : s.pos=s.neg := Nat.cast_inj.mp (sub_eq_zero.mp z)
  simp [unequal,eq,Nat.beq_refl] at checked

def sq (x y : ℝ) (u : Point) : ℝ := (x-u.x)^2+3*(y-u.y)^2

private theorem line (x y : ℝ) (a b : Point) (h : sq x y a=sq x y b) :
    value (dx a b)*x+value (dy a b)*y=value (dn a b) := by
  unfold sq at h
  simp [dx,dy,dn,norm,Nat.cast_add,Nat.cast_mul]
  linear_combination h

/-- The exact signed Cramer certificate rejects a common Euclidean squared
distance of 16 for any three integer sites of the triangular metric. -/
theorem not_common (a b c : Point) (accepted : check a b c=true) (x y : ℝ)
    (ha : sq x y a=16) (hb : sq x y b=16) (hc : sq x y c=16) : False := by
  let D := det (dx a b) (dy a b) (dx a c) (dy a c)
  let X := det (dn a b) (dy a b) (dn a c) (dy a c)
  let Y := det (dx a b) (dn a b) (dx a c) (dn a c)
  let u := difference X (times D (natural a.x))
  let v := difference Y (times D (natural a.y))
  let t := difference (plus (square u) (times (natural 3) (square v))) (times (natural 16) (square D))
  have ab := line x y a b (ha.trans hb.symm)
  have ac := line x y a c (ha.trans hc.symm)
  have hx : (value D:ℝ)*x=value X := by
    simp only [D,X,det,difference_value,times_value]
    linear_combination (value (dy a c))*ab-(value (dy a b))*ac
  have hy : (value D:ℝ)*y=value Y := by
    simp only [D,Y,det,difference_value,times_value]
    linear_combination (value (dx a b))*ac-(value (dx a c))*ab
  have reject : (value t:ℝ)≠0 := value_ne_zero t accepted
  apply reject
  simp only [t,u,v,difference_value,plus_value,square_value,times_value,natural_value,Nat.cast_ofNat]
  rw [←hx,←hy]
  calc _ = (value D:ℝ)^2*(sq x y a-16) := by unfold sq; ring
       _ = 0 := by rw [ha,sub_self,mul_zero]

@[expose] def site (i : Fin 7) : Point :=
  match i.val with
  | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5 | _ => p6

private theorem ordered : ∀ i j k : Fin 7, i<j → j<k →
  (i=0 ∧ j=1 ∧ k=2) ∨
  (i=0 ∧ j=1 ∧ k=3) ∨
  (i=0 ∧ j=1 ∧ k=4) ∨
  (i=0 ∧ j=1 ∧ k=5) ∨
  (i=0 ∧ j=1 ∧ k=6) ∨
  (i=0 ∧ j=2 ∧ k=3) ∨
  (i=0 ∧ j=2 ∧ k=4) ∨
  (i=0 ∧ j=2 ∧ k=5) ∨
  (i=0 ∧ j=2 ∧ k=6) ∨
  (i=0 ∧ j=3 ∧ k=4) ∨
  (i=0 ∧ j=3 ∧ k=5) ∨
  (i=0 ∧ j=3 ∧ k=6) ∨
  (i=0 ∧ j=4 ∧ k=5) ∨
  (i=0 ∧ j=4 ∧ k=6) ∨
  (i=0 ∧ j=5 ∧ k=6) ∨
  (i=1 ∧ j=2 ∧ k=3) ∨
  (i=1 ∧ j=2 ∧ k=4) ∨
  (i=1 ∧ j=2 ∧ k=5) ∨
  (i=1 ∧ j=2 ∧ k=6) ∨
  (i=1 ∧ j=3 ∧ k=4) ∨
  (i=1 ∧ j=3 ∧ k=5) ∨
  (i=1 ∧ j=3 ∧ k=6) ∨
  (i=1 ∧ j=4 ∧ k=5) ∨
  (i=1 ∧ j=4 ∧ k=6) ∨
  (i=1 ∧ j=5 ∧ k=6) ∨
  (i=2 ∧ j=3 ∧ k=4) ∨
  (i=2 ∧ j=3 ∧ k=5) ∨
  (i=2 ∧ j=3 ∧ k=6) ∨
  (i=2 ∧ j=4 ∧ k=5) ∨
  (i=2 ∧ j=4 ∧ k=6) ∨
  (i=2 ∧ j=5 ∧ k=6) ∨
  (i=3 ∧ j=4 ∧ k=5) ∨
  (i=3 ∧ j=4 ∧ k=6) ∨
  (i=3 ∧ j=5 ∧ k=6) ∨
  (i=4 ∧ j=5 ∧ k=6) := by decide +kernel

theorem not_three_ordered (x y : ℝ) (i j k : Fin 7) (ij : i<j) (jk : j<k)
    (a : sq x y (site i)=16) (b : sq x y (site j)=16) (c : sq x y (site k)=16) : False := by
  rcases ordered i j k ij jk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact not_common p0 p1 p2 good012 x y a b c
  · exact not_common p0 p1 p3 good013 x y a b c
  · exact not_common p0 p1 p4 good014 x y a b c
  · exact not_common p0 p1 p5 good015 x y a b c
  · exact not_common p0 p1 p6 good016 x y a b c
  · exact not_common p0 p2 p3 good023 x y a b c
  · exact not_common p0 p2 p4 good024 x y a b c
  · exact not_common p0 p2 p5 good025 x y a b c
  · exact not_common p0 p2 p6 good026 x y a b c
  · exact not_common p0 p3 p4 good034 x y a b c
  · exact not_common p0 p3 p5 good035 x y a b c
  · exact not_common p0 p3 p6 good036 x y a b c
  · exact not_common p0 p4 p5 good045 x y a b c
  · exact not_common p0 p4 p6 good046 x y a b c
  · exact not_common p0 p5 p6 good056 x y a b c
  · exact not_common p1 p2 p3 good123 x y a b c
  · exact not_common p1 p2 p4 good124 x y a b c
  · exact not_common p1 p2 p5 good125 x y a b c
  · exact not_common p1 p2 p6 good126 x y a b c
  · exact not_common p1 p3 p4 good134 x y a b c
  · exact not_common p1 p3 p5 good135 x y a b c
  · exact not_common p1 p3 p6 good136 x y a b c
  · exact not_common p1 p4 p5 good145 x y a b c
  · exact not_common p1 p4 p6 good146 x y a b c
  · exact not_common p1 p5 p6 good156 x y a b c
  · exact not_common p2 p3 p4 good234 x y a b c
  · exact not_common p2 p3 p5 good235 x y a b c
  · exact not_common p2 p3 p6 good236 x y a b c
  · exact not_common p2 p4 p5 good245 x y a b c
  · exact not_common p2 p4 p6 good246 x y a b c
  · exact not_common p2 p5 p6 good256 x y a b c
  · exact not_common p3 p4 p5 good345 x y a b c
  · exact not_common p3 p4 p6 good346 x y a b c
  · exact not_common p3 p5 p6 good356 x y a b c
  · exact not_common p4 p5 p6 good456 x y a b c

theorem not_three (x y : ℝ) {i j k : Fin 7} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : sq x y (site i)=16) (b : sq x y (site j)=16) (c : sq x y (site k)=16) : False := by
  rcases lt_or_gt_of_ne ij with h|h
  · rcases lt_or_gt_of_ne jk with t|t
    · exact not_three_ordered x y i j k h t a b c
    · rcases lt_or_gt_of_ne ik with u|u
      · exact not_three_ordered x y i k j u t a c b
      · exact not_three_ordered x y k i j u h c a b
  · rcases lt_or_gt_of_ne ik with u|u
    · exact not_three_ordered x y j i k h u b a c
    · rcases lt_or_gt_of_ne jk with t|t
      · exact not_three_ordered x y j k i t u b c a
      · exact not_three_ordered x y k j i t h c b a

/-- At every real point, the 35 signed kernel certificates bound the number
of neighbours at the old hexagonal diameter by two. -/
theorem diameter_spokes (x y : ℝ) :
    ((univ : Finset (Fin 7)).filter (fun i => sq x y (site i)=16)).card≤2 := by
  classical
  by_contra! bad
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp bad
  exact not_three x y ij ik jk (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2

end Erdos132.HexagonBareGeometry
#print axioms Erdos132.HexagonBareGeometry.not_common
#print axioms Erdos132.HexagonBareGeometry.not_three
#print axioms Erdos132.HexagonBareGeometry.diameter_spokes
