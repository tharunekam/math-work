import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib

namespace FleetHelpers.CertifiedTriples
open Finset

def present {n : ℕ} (blocks : Array ℕ) (T : Finset (Fin n)) : Bool :=
  let m := ∑ v ∈ T, 2 ^ v.val
  (blocks[m/64]?.getD 0).testBit (m%64)

def family (n : ℕ) (blocks : Array ℕ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard 3).filter (fun T => present blocks T = true)

def marked {n : ℕ} (blocks : Array ℕ) (a b : Fin n) :=
  (family n blocks).filter (fun T => a ∈ T ∧ b ∈ T)

def missing {n : ℕ} (blocks : Array ℕ) (S : Finset (Fin n)) :=
  (S.powersetCard 3).filter (fun T => present blocks T = false)

def bad (n : ℕ) (blocks : Array ℕ) :=
  (univ : Finset (Fin n)).powersetCard 4 |>.filter (fun S => (missing blocks S).card=0)

theorem uniform (n : ℕ) (blocks : Array ℕ) : (family n blocks).IsUniform 3 := by
  intro T h
  exact (mem_powersetCard.mp (mem_filter.mp h).1).2

theorem safe {n : ℕ} (blocks : Array ℕ) (none : (bad n blocks).card=0) :
    ¬ (family n blocks).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S,hs,complete⟩
  have missingEmpty : missing blocks S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T h
    obtain ⟨hT,h0⟩ := Finset.mem_filter.mp h
    have h1 : present blocks T = true := (Finset.mem_filter.mp (complete hT)).2
    simp [h0] at h1
  have badS : S ∈ bad n blocks := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _,hs⟩, by simp [missingEmpty]⟩
  have empty : bad n blocks = ∅ := Finset.card_eq_zero.mp none
  simp [empty] at badS

theorem lower {n e c : ℕ} (blocks : Array ℕ) (a b : Fin n)
    (edges : (family n blocks).card=e) (codegree : (marked blocks a b).card=c)
    (none : (bad n blocks).card=0) :
    e ≤ Hypergraph.extremalNumber n 3 (fun F =>
      ¬ F.ContainsCompleteHypergraph 3 4 ∧ (F.filter (fun T => a ∈ T ∧ b ∈ T)).card=c) := by
  classical
  rw [←edges]
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter]
  exact ⟨Finset.mem_powerset.mpr (fun T h => Finset.mem_powersetCard.mpr
    ⟨subset_univ _,uniform n blocks T h⟩),safe blocks none,codegree⟩

end FleetHelpers.CertifiedTriples
