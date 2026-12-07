import TenCarrierFiveRare
import Batteries.Data.Nat.Lemmas
import Mathlib.Data.List.Nodup

namespace Erdos132.TenResidualExtensions

open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (rareDistances)

theorem mask_of_finite_subset (c : Carrier) (A : Finset Plane) (P : ℕ → Plane)
    (core : ∀ i<10, P i∈A) :
    ∃ m<2^(c.sites-10), ∀ i, i∈c.selected m ↔ i<c.sites ∧ P i∈A := by
  classical
  let b : Fin (c.sites-10) → Bool := fun i=>decide (P (10+i.val)∈A)
  refine ⟨Nat.ofBits b,Nat.ofBits_lt_two_pow b,?_⟩
  intro i
  by_cases hc : i<c.sites
  · by_cases hi : i<10
    · simp [Carrier.selected,hc,hi,core i hi]
    · have cut : i-10 < c.sites-10 := by omega
      have idx : 10+(i-10)=i := by omega
      simp [Carrier.selected,hc,hi,Nat.testBit_ofBits_lt b (i-10) cut,b,idx]
  · simp [Carrier.selected,hc]

/-- Rigidity and coverage alone select the exact physical mask. -/
theorem ambient_five_rare (c : Carrier) (member : c∈models)
    (A : Finset Plane) (large : 10<A.card) (P : ℕ → Plane)
    (core : ∀ i<10, P i∈A) (covered : ∀ q∈A, ∃ i<c.sites, P i=q)
    (separatePoints : ∀ i<c.sites, ∀ j<c.sites, P i=P j → i=j)
    (values : Fin 8 → ℝ) (separate : Function.Injective values) (positive : ∀ h,0≤values h)
    (measure : ∀ i<c.sites, ∀ j<c.sites, sqDist (P i) (P j)=values (Fin.ofNat 8 (c.hue i j))) :
    5≤(rareDistances A).card := by
  classical
  obtain ⟨m,hbound,sel⟩ := mask_of_finite_subset c A P core
  let xs:=c.selected m
  have get (i : Fin xs.length) := (sel (xs.get i)).mp (xs.get_mem i)
  let f : Fin xs.length → A := fun i=>⟨P (xs.get i),(get i).2⟩
  have nodup : xs.Nodup := by
    dsimp [xs,Carrier.selected]
    exact (List.nodup_range).filter _
  have inj : Function.Injective f := by
    intro i j eq
    apply nodup.get_inj_iff.mp
    exact separatePoints _ (get i).1 _ (get j).1 (congrArg Subtype.val eq)
  have surj : Function.Surjective f := by
    intro q
    obtain ⟨i,hi,eq⟩ := covered q.val q.property
    have hx : i∈xs := (sel i).mpr ⟨hi,eq.symm ▸ q.property⟩
    obtain ⟨k,hk⟩ := List.get_of_mem hx
    exact ⟨k,Subtype.ext (show P (xs.get k)=q.val by rw [hk,eq])⟩
  let e:=Equiv.ofBijective f ⟨inj,surj⟩
  have card : xs.length=A.card := by simpa using Fintype.card_congr e
  apply physical_five_rare c member hbound (by change 10<xs.length; omega) A e values separate positive
  intro i j _
  exact measure _ (get i).1 _ (get j).1

#print axioms mask_of_finite_subset
#print axioms ambient_five_rare

end Erdos132.TenResidualExtensions
