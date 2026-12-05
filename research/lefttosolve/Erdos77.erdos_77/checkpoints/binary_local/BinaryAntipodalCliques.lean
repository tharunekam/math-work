prelude
import BinaryAntipodalCaps
import BinaryIsotropic
import RamseyCubeEnum
import BinaryScales

namespace Erdos77Antipodal

open Erdos77Binary Erdos77CubeEnum Erdos77BinaryScale

/-- A labelled monochromatic clique in the actual loopless graph after deleting the origin. -/
def HasClique (n k : Nat) (c : Bool) : Prop :=
  ∃ f : Fin k → Cube (n+1),
    (∀ {i j}, f i = f j → i=j) ∧ (∀ i, f i ≠ origin (n+1)) ∧
    ∀ i j, i≠j → Edge n c (f i) (f j)

private theorem fin_eq {k : Nat} {i j : Fin k} (h : i.val=j.val) : i=j := by
  cases i with
  | mk a ha =>
    cases j with
    | mk b hb =>
      change a=b at h
      cases h
      rfl

private def oddVertex (t : Nat) (c : Bool) (i : Fin (2^t)) : Cube ((2*t+1)+1) :=
  (true,c,duplicate t (decode t i.val))

/-- A fixed leading sheet avoids the deleted origin. Equal coordinate pairs cancel in every dot product. -/
theorem odd_color_clique (t : Nat) (c : Bool) : HasClique (2*t+1) (2^t) c := by
  let f := oddVertex t c
  have inj : ∀ {i j : Fin (2^t)}, f i=f j → i=j := by
    intro i j h
    have d := congrArg (fun x : Cube ((2*t+1)+1) => x.2.2) h
    have htail := duplicate_injective t d
    have equality := congrArg (encode t) htail
    exact fin_eq ((encode_decode i.isLt).symm.trans (equality.trans (encode_decode j.isLt)))
  have survives : ∀ i, f i ≠ origin ((2*t+1)+1) := by
    intro i h
    have impossible : true=false := congrArg Prod.fst h
    contradiction
  refine ⟨f,inj,survives,?_⟩
  intro i j hne
  refine ⟨survives i,survives j,fun h => hne (inj h),?_⟩
  change ((true ^^ true) ^^ ((c && c) ^^ dot (2*t) (duplicate t _) (duplicate t _)))=c
  rw [duplicate_orthogonal]
  cases c <;> rfl

private def padVertex (n : Nat) (u : Cube (n+1)) : Cube ((n+1)+1) := (u.1,false,u.2)
private def unpad (n : Nat) (u : Cube ((n+1)+1)) : Cube (n+1) := (u.1,u.2.2)

/-- Inserting a common zero coordinate embeds both colored graphs and preserves the deleted origin. -/
theorem pad_color_clique {n k : Nat} {c : Bool} (h : HasClique n k c) : HasClique (n+1) k c := by
  obtain ⟨f,hinj,hsurv,hedge⟩ := h
  have inj {u v : Cube (n+1)} (eq : padVertex n u=padVertex n v) : u=v :=
    congrArg (unpad n) eq
  have surv (i : Fin k) : padVertex n (f i) ≠ origin ((n+1)+1) := by
    intro eq
    exact hsurv i (congrArg (unpad n) eq)
  refine ⟨fun i => padVertex n (f i),fun h => hinj (inj h),surv,?_⟩
  intro i j hne
  have edge := hedge i j hne
  refine ⟨surv i,surv j,fun h => hne (hinj (inj h)),?_⟩
  simpa [shade,padVertex,dot] using edge.2.2.2

/-- Every nontrivial tail dimension contains a clique of the stated size in each color. -/
theorem every_dimension_color_clique (n : Nat) (hn : 1≤n) (c : Bool) :
    HasClique n (2^((n-1)/2)) c := by
  let t := (n-1)/2
  have cases' : n=2*t+1 ∨ n=(2*t+1)+1 := by dsimp [t]; omega
  have base := odd_color_clique t c
  change HasClique n (2^t) c
  rcases cases' with odd | even
  · exact odd.symm ▸ base
  · exact even.symm ▸ pad_color_clique base

/-- A clique on k labelled vertices restricts to any smaller labelled set. -/
theorem restrict_color_clique {n k l : Nat} {c : Bool} (h : HasClique n k c) (le : l≤k) :
    HasClique n l c := by
  obtain ⟨f,hinj,hsurv,hedge⟩ := h
  let incl (i : Fin l) : Fin k := ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩
  have inject {i j : Fin l} (eq : incl i = incl j) : i=j := fin_eq (congrArg (fun z : Fin k => z.val) eq)
  exact ⟨fun i => f (incl i),fun h => inject (hinj h),fun i => hsurv (incl i),
    fun i j hne => hedge (incl i) (incl j) (fun h => hne (inject h))⟩

private theorem linear_le_power (r : Nat) : 3*(r+5)+5 ≤ 2^(r+5) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r+1+5=(r+5)+1 by omega,Nat.pow_succ]
    omega

/-- The particular predecessor-compatible coloring already has both forbidden cliques for every k ≥ 18. -/
theorem both_colors_at_scale (k n : Nat) (hk : 18≤k) (dim : n+1=exponent k) :
    ∀ c, HasClique n k c := by
  have rate := (exponent_bounds k).1
  let t := (n-1)/2
  have hn : 1≤n := by omega
  have ht : 5≤t := by dsimp [t]; omega
  have linear : k ≤ 3*t+5 := by dsimp [t]; omega
  have power := linear_le_power (t-5)
  rw [show t-5+5=t by omega] at power
  intro c
  exact restrict_color_clique (every_dimension_color_clique n hn c) (Nat.le_trans linear power)

/-- Both forbidden cliques coexist in the very same graph satisfying the three predecessor bounds. -/
theorem three_bounds_with_both_cliques (k : Nat) (hk : 18≤k) :
    ∃ n, n+1=exponent k ∧ mass (n+1) (fun u => u≠origin _)=(cap k k:Int)-1 ∧
      (∀ u a, mass (n+1) (Edge n a u)≤(cap (k-1) k:Int)-1) ∧
      (∀ u v : Cube (n+1), u≠v → ∀ a,
        mass (n+1) (fun x => Edge n a u x ∧ Edge n a v x)≤(cap (k-2) k:Int)-1) ∧
      (∀ u v w : Cube (n+1), u≠v → u≠w → v≠w → ∀ a,
        mass (n+1) (fun x => Edge n a u x ∧ Edge n a v x ∧ Edge n a w x)≤(cap (k-3) k:Int)-1) ∧
      (∀ c, HasClique n k c) := by
  obtain ⟨n,dim,card,h₁,h₂,h₃⟩ := actual_three_predecessors k (by omega)
  exact ⟨n,dim,card,h₁,h₂,h₃,both_colors_at_scale k n hk dim⟩

end Erdos77Antipodal

#print axioms Erdos77Antipodal.odd_color_clique
#print axioms Erdos77Antipodal.pad_color_clique
#print axioms Erdos77Antipodal.every_dimension_color_clique
#print axioms Erdos77Antipodal.restrict_color_clique

#print axioms Erdos77Antipodal.both_colors_at_scale

#print axioms Erdos77Antipodal.three_bounds_with_both_cliques
