import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CRT24Arithmetic
import Mathlib

namespace MathFleet.W23.A401119

def crt24OneLifts (s : ℕ) : Finset ℕ :=
  (Finset.range 241).map ⟨fun j : ℕ => s + 69615*j, by
    intro i j h
    change s + 69615*i = s + 69615*j at h
    omega⟩

theorem crt24_lifts_disjoint {s t : ℕ} (hs : s<69615) (ht : t<69615) (hne : s≠t) :
    Disjoint (crt24OneLifts s) (crt24OneLifts t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hy
  change s+69615*i=x at hi
  change t+69615*j=x at hj
  have hsi : (s+69615*i)%69615=s := by omega
  have htj : (t+69615*j)%69615=t := by omega
  exact hne (hsi.symm.trans ((congrArg (fun v:ℕ=>v%69615) (hi.trans hj.symm)).trans htj))

def crt24NormalizedLifts : Finset ℕ :=
  (crt24OneLifts 69614).disjUnion
    ((crt24OneLifts 49724).disjUnion (crt24OneLifts 39779)
      (crt24_lifts_disjoint (by decide) (by decide) (by decide))) (by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        rcases Finset.mem_disjUnion.mp hy with hy|hy
        · exact Finset.disjoint_left.mp (crt24_lifts_disjoint
            (by decide : 69614<69615) (by decide : 49724<69615) (by decide)) hx hy
        · exact Finset.disjoint_left.mp (crt24_lifts_disjoint
            (by decide : 69614<69615) (by decide : 39779<69615) (by decide)) hx hy)

def crt24NormalizedUnits : Finset ℕ :=
  crt24NormalizedLifts.filter (fun d => Nat.Coprime d 16777215)

theorem crt24_normalized_lift_card : crt24NormalizedLifts.card = 723 := by
  simp only [crt24NormalizedLifts, Finset.card_disjUnion, crt24OneLifts, Finset.card_map,
    Finset.card_range]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem crt24_normalized_unit_card : crt24NormalizedUnits.card = 720 := by decide +kernel

theorem crt24_mem_normalized_units {d : ℕ} (hd : d < 16777215)
    (hc : Nat.Coprime d 16777215) (hs : d % 69615 ∈ crt24Seeds) :
    d ∈ crt24NormalizedUnits := by
  apply Finset.mem_filter.mpr
  refine ⟨?_,hc⟩
  have hmem (s : ℕ) (he : d%69615=s) : d∈crt24OneLifts s := by
    apply Finset.mem_map.mpr
    refine ⟨d/69615,Finset.mem_range.mpr (by omega),?_⟩
    change s+69615*(d/69615)=d
    rw [← he]
    exact Nat.mod_add_div d 69615
  simp only [crt24Seeds, Finset.mem_insert, Finset.mem_singleton] at hs
  simp only [crt24NormalizedLifts, Finset.mem_disjUnion]
  exact hs.imp (hmem _ ) (fun h => h.imp (hmem _) (hmem _))

end MathFleet.W23.A401119
