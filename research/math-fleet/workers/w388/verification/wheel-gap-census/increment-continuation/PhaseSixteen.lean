import CanonicalEndpoints
import Mathlib.Data.Fintype.EquivFin

/-!
# A phase at which three new primes increase the genuine maximal cover by sixteen

When both endpoints survive at two, three, five and seven and their difference
is two modulo 210, the two flanks can be patched with just three distinct new
primes. The small certificate checks the fifteen possible pairs of old classes
at five and seven, and the proof preserves every older residue up to translation.
-/

namespace WheelPhase
open WheelBoundary

def sidePos (N t j : ℕ) := if j ≤ t then j else N+j

/-- The first t among L new positions lie on the left of the shifted old interval. -/
theorem patch_two_sides {a : ℕ → ℕ} {x z N L t : ℕ} {P S : Finset ℕ}
    (xz : x ≤ z) (tL : t ≤ L) (old : CoversWith a x N)
    (fresh : ∀ p ∈ P, x < p ∧ p ≤ z ∧ p.Prime) (room : S.card ≤ P.card)
    (side : ∀ j ∈ Finset.Icc 1 L, j ∉ S →
      ∃ p ≤ x, p.Prime ∧ sidePos N t j ≡ a p+t [MOD p]) :
    Green46.IsCoveredByResidues z (N+L) := by
  classical
  obtain ⟨e : S ↪ P⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card P by simpa only [Fintype.card_coe] using room)
  let b (p : ℕ) := if h : ∃ j : S, (e j).1 = p then sidePos N t h.choose.1 else a p+t
  have keep {p : ℕ} (px : p ≤ x) : b p=a p+t := by
    have notNew : ¬ ∃ j : S, (e j).1=p := by
      rintro ⟨j,eq⟩
      have lower := (fresh _ (e j).2).1
      omega
    exact dif_neg notNew
  have chosen (j : S) : b (e j).1=sidePos N t j.1 := by
    have h : ∃ w : S, (e w).1=(e j).1 := ⟨j,rfl⟩
    have eq : h.choose=j := e.injective (Subtype.ext h.choose_spec)
    simp only [b,dif_pos h,eq]
  have patch (j : ℕ) (hj : j ∈ Finset.Icc 1 L) :
      ∃ p ≤ z, p.Prime ∧ sidePos N t j ≡ b p [MOD p] := by
    by_cases saved : j ∈ S
    · let w : S := ⟨j,saved⟩
      obtain ⟨_,pz,hp⟩ := fresh _ (e w).2
      exact ⟨(e w).1,pz,hp,by simpa only [chosen w] using
        (Nat.ModEq.rfl : sidePos N t j ≡ sidePos N t j [MOD (e w).1])⟩
    · obtain ⟨p,px,hp,hit⟩ := side j hj saved
      exact ⟨p,px.trans xz,hp,by simpa only [keep px] using hit⟩
  refine ⟨b,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  by_cases left : n ≤ t
  · simpa only [sidePos,if_pos left] using patch n (Finset.mem_Icc.mpr ⟨lo,by omega⟩)
  · by_cases mid : n ≤ N+t
    · obtain ⟨p,px,hp,hit⟩ := old (n-t) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      have eq : n-t+t=n := by omega
      exact ⟨p,px.trans xz,hp,by simpa only [eq,keep px] using hit.add_right t⟩
    · have ext : ¬ n-N ≤ t := by omega
      have eq : N+(n-N)=n := by omega
      simpa only [sidePos,if_neg ext,eq] using patch (n-N) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)

private def v (t j : ℕ) := if j ≤ t then j else 1+j

private def hit (a5 a7 t j : ℕ) : Bool :=
  (v t j%2 == (1+t)%2) || (v t j%3 == (1+t)%3) ||
  (v t j%5 == (a5+t)%5) || (v t j%7 == (a7+t)%7)

private def missing (a5 a7 t : ℕ) := (Finset.Icc 1 16).filter (fun j => hit a5 a7 t j=false)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem splits :
    ∀ a5 : Fin 5, ∀ a7 : Fin 7, (a5 : ℕ) ≠ 0 → (a5 : ℕ) ≠ 2 →
      (a7 : ℕ) ≠ 0 → (a7 : ℕ) ≠ 2 → ∃ t : Fin 17, (missing a5 a7 t).card ≤ 3 := by decide

/-- The case N+1 ≡ 2 mod 210 forces a gain of 16 with three available new primes. -/
theorem canonical_sixteen_of_phase_two {x z : ℕ} {P : Finset ℕ} (hx : 7 ≤ x)
    (xz : x ≤ z) (three : 3 ≤ P.card) (fresh : ∀ p ∈ P, x < p ∧ p ≤ z ∧ p.Prime)
    (phase : Erdos687.Y x+1 ≡ 2 [MOD 210]) : Erdos687.Y x + 16 ≤ Erdos687.Y z := by
  classical
  let N := Erdos687.Y x
  obtain ⟨a,old⟩ := canonical_attainment x
  have oldN : CoversWith a x N := old
  have endpoint {p : ℕ} (px : p ≤ x) (hp : p.Prime) (pd : p ∣ 210) :
      a p%p ≠ 0 ∧ a p%p ≠ 2%p := by
    obtain ⟨zero,last⟩ := maximal_avoids_boundaries old px hp
    refine ⟨fun h => zero (by simpa only [Nat.ModEq, Nat.zero_mod] using h.symm),?_⟩
    intro h
    exact last ((phase.of_dvd pd).trans h.symm)
  have e2 := endpoint (by omega : 2 ≤ x) Nat.prime_two (by decide)
  have e3 := endpoint (by omega : 3 ≤ x) Nat.prime_three (by decide)
  have e5 := endpoint (by omega : 5 ≤ x) (by decide : Nat.Prime 5) (by decide)
  have e7 := endpoint hx (by decide : Nat.Prime 7) (by decide)
  have r2 : 1 ≡ a 2 [MOD 2] := by change 1%2=a 2%2; omega
  have r3 : 1 ≡ a 3 [MOD 3] := by change 1%3=a 3%3; omega
  let a5 : Fin 5 := ⟨a 5%5, Nat.mod_lt _ (by decide)⟩
  let a7 : Fin 7 := ⟨a 7%7, Nat.mod_lt _ (by decide)⟩
  obtain ⟨t,small⟩ := splits a5 a7 e5.1 e5.2 e7.1 e7.2
  have equiv {p : ℕ} (pd : p ∣ 210) (j : ℕ) : sidePos N t j ≡ v t j [MOD p] := by
    by_cases h : j ≤ t
    · simpa only [sidePos,v,if_pos h] using (Nat.ModEq.rfl : j ≡ j [MOD p])
    · have base : N ≡ 1 [MOD 210] := Nat.ModEq.add_right_cancel' 1 phase
      simpa only [sidePos,v,if_neg h] using (base.of_dvd pd).add_right j
  have side (j : ℕ) (hj : j ∈ Finset.Icc 1 16) (hm : j ∉ missing a5 a7 t) :
      ∃ p ≤ x, p.Prime ∧ sidePos N t j ≡ a p+(t:ℕ) [MOD p] := by
    have h : hit a5 a7 t j=true := by
      cases hh : hit a5 a7 t j with
      | false => exact (hm (Finset.mem_filter.mpr ⟨hj,hh⟩)).elim
      | true => rfl
    have cases : (v t j ≡ 1+(t:ℕ) [MOD 2]) ∨ (v t j ≡ 1+(t:ℕ) [MOD 3]) ∨
        (v t j ≡ (a5:ℕ)+(t:ℕ) [MOD 5]) ∨ (v t j ≡ (a7:ℕ)+(t:ℕ) [MOD 7]) := by
      simpa [hit,Nat.ModEq,or_assoc] using h
    rcases cases with h|h|h|h
    · exact ⟨2,by omega,Nat.prime_two,(equiv (by decide : 2 ∣ 210) j).trans (h.trans (r2.add_right _))⟩
    · exact ⟨3,by omega,Nat.prime_three,(equiv (by decide : 3 ∣ 210) j).trans (h.trans (r3.add_right _))⟩
    · exact ⟨5,by omega,by decide,(equiv (by decide : 5 ∣ 210) j).trans
        (h.trans ((Nat.mod_modEq (a 5) 5).add_right _))⟩
    · exact ⟨7,hx,by decide,(equiv (by decide : 7 ∣ 210) j).trans
        (h.trans ((Nat.mod_modEq (a 7) 7).add_right _))⟩
  have gain := patch_two_sides xz (by have := t.isLt; omega : (t:ℕ) ≤ 16)
    oldN fresh (small.trans three) side
  exact le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues z n})
    ⟨primorial z,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ gain

#print axioms patch_two_sides
#print axioms canonical_sixteen_of_phase_two

end WheelPhase
