import ThirteenBisectors
import TransposedPairs

namespace Erdos132.ThirteenBisectors
open Finset
open scoped Classical
open Erdos132.BisectorCounting (shared)
open Erdos132.BisectorReflections (Plane mirror two_fixed)
open Erdos132.TransposedPairs (transposes)
open Erdos132.ScarceColourCover (spectrum)
open OMA.S_erdos_132 (rareDistances)

theorem critical_shared_nonempty {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2) (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6) :
    (shared dist A).Nonempty := by
  classical
  by_contra no
  have allZero (P) (hP : P ∈ A.powersetCard 2) : (Erdos132.BisectorCounting.centers dist A P).card-1=0 := by
    by_contra nz
    exact no ⟨P,mem_filter.mpr ⟨hP,by omega⟩⟩
  have ex := critical_excess size levels few noTen
  rw [sum_eq_zero allZero] at ex
  omega

theorem distinct_mirrors {A : Finset Plane} (size : A.card=13) (seven : 7 ≤ (shared dist A).card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      ({a,b}:Finset Plane) ∈ shared dist A ∧ ({c,d}:Finset Plane) ∈ shared dist A ∧
        mirror a b ≠ mirror c d := by
  classical
  obtain ⟨P,hP⟩ := card_pos.mp (show 0 < (shared dist A).card by omega)
  obtain ⟨a,ha,b,hb,ab,rfl,_sa,_sb,u,hu,v,hv,uv,fu,fv⟩ := two_fixed hP
  let f : Plane → Plane := mirror a b
  have miss : ∃ Q ∈ shared dist A, ¬ transposes f Q := by
    by_contra! allQ
    have Fsub : ({u,v}:Finset Plane) ⊆ A := by simp [hu,hv]
    have fixed (x : Plane) (hx : x ∈ ({u,v}:Finset Plane)) : f x=x := by
      rcases mem_insert.mp hx with rfl|hx
      · exact fu
      · obtain rfl := mem_singleton.mp hx
        exact fv
    have cap := Erdos132.TransposedPairs.bound A {u,v} (shared dist A) f
      (fun Q hQ => (mem_filter.mp hQ).1) allQ Fsub fixed
    rw [size,Finset.card_insert_of_notMem (by simpa using uv : u ∉ ({v}:Finset Plane)),
      Finset.card_singleton] at cap
    omega
  obtain ⟨Q,hQ,no⟩ := miss
  obtain ⟨c,hc,d,hd,cd,rfl,sc,sd,_⟩ := two_fixed hQ
  refine ⟨a,ha,b,hb,c,hc,d,hd,hP,hQ,?_⟩
  intro same
  apply no
  exact ⟨c,d,cd,rfl,by change mirror a b c=d; rw [same]; exact sc,
    by change mirror a b d=c; rw [same]; exact sd⟩

theorem critical_distinct_mirrors {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2) (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6)
    (lineCap : ∀ B ⊆ A, Collinear ℝ (B : Set Plane) → B.card ≤ 2) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      ({a,b}:Finset Plane) ∈ shared dist A ∧ ({c,d}:Finset Plane) ∈ shared dist A ∧
        mirror a b ≠ mirror c d :=
  distinct_mirrors size (no_three_collinear size levels few noTen lineCap)

end Erdos132.ThirteenBisectors
#print axioms Erdos132.ThirteenBisectors.distinct_mirrors
#print axioms Erdos132.ThirteenBisectors.critical_distinct_mirrors
