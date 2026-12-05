import CollinearRare
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.AngularCount

open Erdos132.CollinearRare Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical BigOperators InnerProductSpace

abbrev Pair := Plane × Plane

def offset (e : Pair) := e.1-e.2

noncomputable def axis (v : Plane) : Finset Plane := {v,-v}

noncomputable def edges (A : Finset Plane) (d : ℝ) :=
  A.offDiag.filter (fun e => dist e.1 e.2 = d)

noncomputable def axes (A : Finset Plane) (d : ℝ) := (edges A d).image (fun e => axis (offset e))

noncomputable def bases (A : Finset Plane) (v : Plane) := A.filter (fun p => p+v ∈ A)

noncomputable def vectors (A : Finset Plane) := A.offDiag.image offset

theorem axis_cases {v w : Plane} (h : axis v=axis w) : v=w ∨ v= -w := by
  have hv : v ∈ axis v := by simp [axis]
  rw [h] at hv
  simpa [axis] using hv

private theorem fiber_bound (A : Finset Plane) (d : ℝ) (m : ℕ)
    (small : ∀ v ∈ vectors A, ‖v‖=d → (bases A v).card ≤ m) (k : Finset Plane) (hk : k ∈ axes A d) :
    ((edges A d).filter fun e => axis (offset e)=k).card ≤ 2*m := by
  classical
  obtain ⟨e,he,eq⟩ := mem_image.mp hk
  let v := offset e
  have hv : v ∈ vectors A := mem_image_of_mem _ (mem_filter.mp he).1
  have size : ‖v‖=d := by simpa only [v,offset,←dist_eq_norm] using (mem_filter.mp he).2
  let T := (bases A v).image (fun p => (p+v,p))
  have cover : ((edges A d).filter fun f => axis (offset f)=k) ⊆ T ∪ T.image Prod.swap := by
    rintro ⟨x,y⟩ hf
    obtain ⟨hf,hk⟩ := mem_filter.mp hf
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp hf).1
    have same : axis (x-y)=axis v := hk.trans eq.symm
    rcases axis_cases same with xy | xy
    · have target : y+v=x := by rw [←xy]; abel
      exact mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by simpa only [target] using hx⟩,Prod.ext target rfl⟩)
    · have target : x+v=y := by
        calc
          x+v = x+(-(x-y)) := by rw [xy,neg_neg]
          _ = y := by abel
      apply mem_union_right
      exact mem_image.mpr ⟨(y,x),mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa only [target] using hy⟩,
        Prod.ext target rfl⟩,rfl⟩
  have bound := (card_le_card cover).trans (card_union_le T (T.image Prod.swap))
  have ht : T.card ≤ (bases A v).card := card_image_le
  have hs : (T.image Prod.swap).card ≤ T.card := card_image_le
  have hb := small v hv size
  omega

theorem multiplicity_bound (A : Finset Plane) (d : ℝ) (m : ℕ)
    (small : ∀ v ∈ vectors A, ‖v‖=d → (bases A v).card ≤ m) :
    pairMultiplicity A d ≤ (axes A d).card*m := by
  classical
  have bound : (edges A d).card ≤ (axes A d).card*(2*m) := calc
    _ = ∑ k ∈ axes A d, ((edges A d).filter fun e => axis (offset e)=k).card :=
      card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem _ h)
    _ ≤ ∑ _ ∈ axes A d, 2*m := sum_le_sum (fun k hk => fiber_bound A d m small k hk)
    _ = _ := by simp
  change (edges A d).card / 2 ≤ _
  apply Nat.div_le_of_le_mul
  simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using bound

/-- A pin in an open half-plane contributes at most one endpoint per
unoriented axis and length. -/
theorem pin_bound_in (A S : Finset Plane) (p w : Plane) (D : Finset ℝ) (B : ℕ) (hp : p ∈ A)
    (inside : S ⊆ A) (forward : ∀ x ∈ S, 0 < ⟪w,x-p⟫_ℝ)
    (rare : ∀ x ∈ S, dist x p ∈ D)
    (directions : ∀ d ∈ D, (axes A d).card ≤ B) : S.card ≤ D.card*B := by
  classical
  have each (d : ℝ) (hd' : d ∈ D) : (S.filter fun x => dist x p=d).card ≤ B := by
    apply le_trans _ (directions d hd')
    apply card_le_card_of_injOn (fun x => axis (x-p))
    · intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      have ne : x ≠ p := by
        intro eq
        simpa [eq] using forward x hx
      exact mem_image.mpr ⟨(x,p),mem_filter.mpr ⟨mem_offDiag.mpr ⟨inside hx,hp,ne⟩,hd⟩,rfl⟩
    · intro x hx y hy eq
      rcases axis_cases eq with same | opp
      · exact sub_left_inj.mp same
      · have px := forward x (mem_filter.mp hx).1
        have py := forward y (mem_filter.mp hy).1
        rw [opp,inner_neg_right] at px
        linarith
  calc
    S.card = ∑ d ∈ D, (S.filter fun x => dist x p=d).card :=
      card_eq_sum_card_fiberwise rare
    _ ≤ ∑ _ ∈ D, B := sum_le_sum (fun d hd => each d hd)
    _ = _ := by simp

theorem pin_bound (A S : Finset Plane) (p w : Plane) (B : ℕ) (hp : p ∈ A)
    (inside : S ⊆ A) (forward : ∀ x ∈ S, 0 < ⟪w,x-p⟫_ℝ)
    (rare : ∀ x ∈ S, dist x p ∈ rareDistances A)
    (directions : ∀ d : ℝ, (axes A d).card ≤ B) : S.card ≤ (rareDistances A).card*B :=
  pin_bound_in A S p w (rareDistances A) B hp inside forward rare (fun d _ => directions d)

end Erdos132.AngularCount

#print axioms Erdos132.AngularCount.multiplicity_bound
#print axioms Erdos132.AngularCount.pin_bound
