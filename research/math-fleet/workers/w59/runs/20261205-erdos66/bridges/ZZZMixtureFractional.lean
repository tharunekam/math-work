import ZZOptimalMixture

/-! The seven compulsory donors disagree at precisely 91 concrete coordinates. -/

open Finset

namespace Erdos66Certificates.Mixture4383

private def part (S : Finset ℕ) (n w : ℕ) : ℕ := if n ∈ S then w else 0

private theorem part_le (S : Finset ℕ) (n w : ℕ) : part S n w ≤ w := by
  unfold part
  split <;> omega

def numerator (w : Weights) (n : ℕ) : ℕ :=
  part donorA.support n w.a +
    part donorB.support n w.b +
    part donorC.support n w.c +
    part donorD.support n w.d +
    part donorE.support n w.e +
    part donorF.support n w.f +
    part donorG.support n w.g +
    part donorH.support n w.h +
    part donorI.support n w.i

private def combined : Finset ℕ := (donorA.support ∪ (donorB.support ∪ (donorD.support ∪ (donorE.support ∪ (donorF.support ∪ (donorG.support ∪ donorH.support))))))

private def common : Finset ℕ := (donorA.support ∩ (donorB.support ∩ (donorD.support ∩ (donorE.support ∩ (donorF.support ∩ (donorG.support ∩ donorH.support))))))

def disputed : Finset ℕ := combined \ common

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem disputed_card : disputed.card = 91 := by decide +kernel

/-- Every admissible convex mixture takes strictly fractional values at the
same 91 positions after its positive integer weights are normalized. -/
theorem disputed_fractional (w : Weights) (hw : Feasible w) (hm : 0 < mass w)
    {n : ℕ} (hn : n ∈ disputed) : 0 < numerator w n ∧ numerator w n < mass w := by
  obtain ⟨pa,pb,pd,pe,pf,pg,ph⟩ := seven_positive w hw hm
  obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hn
  simp only [combined, Finset.mem_union] at hin
  simp only [common, Finset.mem_inter] at hout
  constructor
  · unfold numerator
    rcases hin with ha | hb | hd | he | hf | hg | hh
    · have h : part donorA.support n w.a = w.a := by simp [part, ha]
      omega
    · have h : part donorB.support n w.b = w.b := by simp [part, hb]
      omega
    · have h : part donorD.support n w.d = w.d := by simp [part, hd]
      omega
    · have h : part donorE.support n w.e = w.e := by simp [part, he]
      omega
    · have h : part donorF.support n w.f = w.f := by simp [part, hf]
      omega
    · have h : part donorG.support n w.g = w.g := by simp [part, hg]
      omega
    · have h : part donorH.support n w.h = w.h := by simp [part, hh]
      omega
  · by_contra! h
    unfold numerator mass at h
    have qa := part_le donorA.support n w.a
    have qb := part_le donorB.support n w.b
    have qc := part_le donorC.support n w.c
    have qd := part_le donorD.support n w.d
    have qe := part_le donorE.support n w.e
    have qf := part_le donorF.support n w.f
    have qg := part_le donorG.support n w.g
    have qh := part_le donorH.support n w.h
    have qi := part_le donorI.support n w.i
    apply hout
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · by_contra hmiss
      have hz : part donorA.support n w.a = 0 := by simp [part, hmiss]
      omega
    · by_contra hmiss
      have hz : part donorB.support n w.b = 0 := by simp [part, hmiss]
      omega
    · by_contra hmiss
      have hz : part donorD.support n w.d = 0 := by simp [part, hmiss]
      omega
    · by_contra hmiss
      have hz : part donorE.support n w.e = 0 := by simp [part, hmiss]
      omega
    · by_contra hmiss
      have hz : part donorF.support n w.f = 0 := by simp [part, hmiss]
      omega
    · by_contra hmiss
      have hz : part donorG.support n w.g = 0 := by simp [part, hmiss]
      omega
    · by_contra hmiss
      have hz : part donorH.support n w.h = 0 := by simp [part, hmiss]
      omega

theorem optimal_fractional_iff (n : ℕ) :
    0 < numerator optimal n ∧ numerator optimal n < mass optimal ↔ n ∈ disputed := by
  constructor
  · intro hf
    have hu : n ∈ combined := by
      by_contra hnone
      simp only [combined, Finset.mem_union, not_or] at hnone
      obtain ⟨ha,hb,hd,he,hf,hg,hh⟩ := hnone
      simpa [numerator, optimal, part, ha, hb, hd, he, hf, hg, hh] using hf.1
    refine Finset.mem_sdiff.mpr ⟨hu,?_⟩
    intro hall
    simp only [common, Finset.mem_inter] at hall
    obtain ⟨ha,hb,hd,he,hf,hg,hh⟩ := hall
    simpa [numerator, mass, optimal, part, ha, hb, hd, he, hf, hg, hh] using hf.2
  · exact disputed_fractional optimal optimal_feasible (by decide +kernel)

end Erdos66Certificates.Mixture4383

#print axioms Erdos66Certificates.Mixture4383.disputed_card
#print axioms Erdos66Certificates.Mixture4383.disputed_fractional
#print axioms Erdos66Certificates.Mixture4383.optimal_fractional_iff
