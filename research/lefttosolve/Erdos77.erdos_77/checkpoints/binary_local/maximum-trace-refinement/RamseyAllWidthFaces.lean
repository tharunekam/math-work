import RamseyTraceConvexity
import Mathlib.Data.Finset.Powerset

namespace Erdos77TraceConvex

open Finset

private theorem incidence {X Y : Type*} (S : Finset X) (T : Finset Y)
    (R : X → Y → Prop) [DecidableRel R] :
    (∑ x∈S,(T.filter (R x)).card) = ∑ y∈T,(S.filter (fun x => R x y)).card := by
  simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]

/-- All trace widths contribute simultaneously. A lower bound d for
the integer mean of the present coordinates forces every face moment. -/
private theorem moment_cap {V P : Type*} [DecidableEq V] (I : Finset V) (X : Finset P)
    (present : P → Finset V) (sub : ∀ x∈X,present x⊆I) (r B : ℕ)
    (caps : ∀ J∈I.powersetCard r,(X.filter (fun x => J⊆present x)).card≤B) :
    (∑ x∈X,(present x).card.choose r)≤I.card.choose r*B := by
  classical
  let sets := I.powersetCard r
  have rows (x : P) (hx : x∈X) :
      sets.filter (fun J => J⊆present x)=(present x).powersetCard r := by
    ext J
    simp only [sets,Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_,count⟩,inside⟩
      exact ⟨inside,count⟩
    · rintro ⟨inside,count⟩
      exact ⟨⟨inside.trans (sub x hx),count⟩,inside⟩
  calc
    _ = ∑ x∈X,(sets.filter (fun J => J⊆present x)).card := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [rows x hx,Finset.card_powersetCard]
    _ = ∑ J∈sets,(X.filter (fun x => J⊆present x)).card :=
      incidence X sets (fun x J => J⊆present x)
    _ ≤ ∑ _J∈sets,B := Finset.sum_le_sum caps
    _ = _ := by
      simp only [sets,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_powersetCard]

/-- All trace widths contribute simultaneously. A lower bound d for
the integer mean of the present coordinates forces every face moment. -/
theorem all_widths {V P : Type*} [DecidableEq V] (I : Finset V) (X : Finset P)
    (present : P → Finset V) (sub : ∀ x∈X,present x⊆I) (d r B : ℕ)
    (mean : X.card*d≤∑ x∈X,(present x).card)
    (caps : ∀ J∈I.powersetCard r,(X.filter (fun x => J⊆present x)).card≤B) :
    X.card*d.choose r≤I.card.choose r*B := by
  exact (choose_at_mean X _ d r mean).trans (moment_cap I X present sub r B caps)

/-- First coordinate caps alone imply a lower bound for the present
mean. This retains all N traces, regardless of their individual widths. -/
private theorem column_sum {V P : Type*} [DecidableEq V] (I : Finset V) (X : Finset P)
    (present : P → Finset V) (sub : ∀ x∈X,present x⊆I) (D : ℕ)
    (cols : ∀ i∈I,(X.filter (fun x => i∉present x)).card≤D) :
    I.card*X.card≤(∑ x∈X,(present x).card)+I.card*D := by
  classical
  have per (i : V) (hi : i∈I) :
      X.card≤(X.filter (fun x => i∈present x)).card+D := by
    have split := X.card_filter_add_card_filter_not (fun x => i∈present x)
    have miss := cols i hi
    omega
  have total := Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at total
  have swap := incidence X I (fun x i => i∈present x)
  rw [← swap] at total
  have row (x : P) (hx : x∈X) : I.filter (fun i => i∈present x)=present x := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨sub x hx h,h⟩⟩
  have eq : (∑ x∈X,(I.filter (fun i => i∈present x)).card)=∑ x∈X,(present x).card := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [row x hx]
  rw [eq] at total
  omega
/-- First coordinate caps alone imply a lower bound for the present
mean. This retains all N traces, regardless of their individual widths. -/
theorem mean_from_columns {V P : Type*} [DecidableEq V] (I : Finset V) (X : Finset P)
    (present : P → Finset V) (sub : ∀ x∈X,present x⊆I) (D d : ℕ)
    (cols : ∀ i∈I,(X.filter (fun x => i∉present x)).card≤D)
    (budget : X.card*d+I.card*D≤I.card*X.card) :
    X.card*d≤∑ x∈X,(present x).card := by
  have h := column_sum I X present sub D cols
  omega

/-- A closed linear inequality in the population N=|X|. Every d from
zero to the number of coordinates and every nonzero moment give a cut. -/
theorem affine_population {V P : Type*} [DecidableEq V] (I : Finset V) (X : Finset P)
    (present : P → Finset V) (sub : ∀ x∈X,present x⊆I) (D d s B : ℕ) (dm : d≤I.card)
    (cols : ∀ i∈I,(X.filter (fun x => i∉present x)).card≤D)
    (caps : ∀ J∈I.powersetCard (s+1),(X.filter (fun x => J⊆present x)).card≤B) :
    X.card*(d.choose (s+1)+(I.card-d)*d.choose s) ≤
      I.card.choose (s+1)*B+(I.card*D)*d.choose s := by
  classical
  let n := X.card
  let m := I.card
  let p := d.choose s
  let q := d.choose (s+1)
  let U := ∑ x∈X,(present x).card
  let Y := ∑ x∈X,(present x).card.choose (s+1)
  have a := affine_sum X (fun x => (present x).card) d s
  change n*q+U*p≤Y+(n*d)*p at a
  have h := column_sum I X present sub D cols
  change m*n≤U+m*D at h
  have b := Nat.mul_le_mul_right p h
  rw [Nat.add_mul] at b
  have c := moment_cap I X present sub (s+1) B caps
  change Y≤m.choose (s+1)*B at c
  have expand : (m*n)*p=(n*d)*p+n*((m-d)*p) := by
    calc
      _ = ((d+(m-d))*n)*p := by rw [show d+(m-d)=m by dsimp [m]; omega]
      _ = _ := by rw [Nat.add_mul,Nat.add_mul]; ac_rfl
  rw [expand] at b
  change n*(q+(m-d)*p)≤m.choose (s+1)*B+(m*D)*p
  rw [Nat.mul_add]
  omega


end Erdos77TraceConvex

#print axioms Erdos77TraceConvex.all_widths
#print axioms Erdos77TraceConvex.mean_from_columns

#print axioms Erdos77TraceConvex.affine_population
