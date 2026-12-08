import Mathlib

namespace Erdos132.DoublingTerminal

/-- Determinant of twice the anchored Gram matrix for four sites. -/
def gram {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (2*a)*(2*b)*(2*c) + 2*(a+b-d)*(a+c-e)*(b+c-f) -
    (2*a)*(b+c-f)^2 - (2*b)*(a+c-e)^2 - (2*c)*(a+b-d)^2

theorem planar_gram (x y u v s t : ℝ) :
    gram (x^2+y^2) (u^2+v^2) (s^2+t^2)
      ((x-u)^2+(y-v)^2) ((x-s)^2+(y-t)^2) ((u-s)^2+(v-t)^2) = 0 := by
  unfold gram
  ring

theorem map_gram {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (a b c d e f : R) :
    g (gram a b c d e f) = gram (g a) (g b) (g c) (g d) (g e) (g f) := by
  simp [gram]

theorem gram_scale {R : Type*} [CommRing R] (k a b c d e f : R) :
    gram (k*a) (k*b) (k*c) (k*d) (k*e) (k*f) = k^3 * gram a b c d e f := by
  unfold gram
  ring

/-- Six powers of four cannot be the normalized squared distances of four planar sites. -/
theorem powers4_gram_ne_zero (a b c d e f : ℕ) :
    gram (4^a : ℤ) (4^b) (4^c) (4^d) (4^e) (4^f) ≠ 0 := by
  intro h
  have h' := congrArg (Int.castRingHom (ZMod 3)) h
  rw [map_gram] at h'
  have h4 : (Int.castRingHom (ZMod 3)) 4 = 1 := by decide
  simp only [map_pow, h4, one_pow, map_zero] at h'
  exact (by decide : gram (1 : ZMod 3) 1 1 1 1 1 ≠ 0) h'

theorem scaled_powers4_gram_ne_zero (k : ℝ) (hk : k ≠ 0)
    (a b c d e f : ℕ) :
    gram (k*4^a) (k*4^b) (k*4^c) (k*4^d) (k*4^e) (k*4^f) ≠ 0 := by
  intro h
  rw [gram_scale] at h
  have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hk)
  have hc : ((gram (4^a : ℤ) (4^b) (4^c) (4^d) (4^e) (4^f) : ℤ) : ℝ) = 0 := by
    change (Int.castRingHom ℝ) (gram (4^a : ℤ) (4^b) (4^c) (4^d) (4^e) (4^f)) = 0
    rw [map_gram]
    simpa using hz
  exact powers4_gram_ne_zero a b c d e f (by exact_mod_cast hc)

theorem rescale_power (M x : ℝ) (a K : ℕ) (ha : a ≤ K)
    (h : M = 4^a*x) : x = (M/4^K)*4^(K-a) := by
  have hp : (4 : ℝ)^K = 4^a * 4^(K-a) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  calc
    x = (x * 4^K) / 4^K := by
      field_simp
    _ = (M * 4^(K-a)) / 4^K := by rw [hp, h]; ring
    _ = (M / 4^K)*4^(K-a) := by ring

theorem common_endpoint_impossible
    (M A B C D E F : ℝ) (hM : M ≠ 0)
    (a b c d e f : ℕ)
    (ha : M = 4^a*A) (hb : M = 4^b*B) (hc : M = 4^c*C)
    (hd : M = 4^d*D) (he : M = 4^e*E) (hf : M = 4^f*F)
    (hg : gram A B C D E F = 0) : False := by
  let K := a+b+c+d+e+f
  let k := M/(4:ℝ)^K
  have hk : k ≠ 0 := div_ne_zero hM (pow_ne_zero _ (by norm_num))
  have hA : A = k*4^(K-a) := rescale_power M A a K (by dsimp [K]; omega) ha
  have hB : B = k*4^(K-b) := rescale_power M B b K (by dsimp [K]; omega) hb
  have hC : C = k*4^(K-c) := rescale_power M C c K (by dsimp [K]; omega) hc
  have hD : D = k*4^(K-d) := rescale_power M D d K (by dsimp [K]; omega) hd
  have hE : E = k*4^(K-e) := rescale_power M E e K (by dsimp [K]; omega) he
  have hF : F = k*4^(K-f) := rescale_power M F f K (by dsimp [K]; omega) hf
  rw [hA,hB,hC,hD,hE,hF] at hg
  exact scaled_powers4_gram_ne_zero k hk (K-a) (K-b) (K-c) (K-d) (K-e) (K-f) hg

/-- Each positive label reaches a terminal along its finite quadrupling chain. -/
theorem finite_terminal (S : Finset ℝ) (hpos : ∀ x ∈ S, 0 < x)
    (d : ℝ) (hd : d ∈ S) :
    ∃ e ∈ S, (∃ k : ℕ, e = 4^k*d) ∧ 4*e ∉ S := by
  classical
  let T := S.filter (fun e => ∃ k : ℕ, e = 4^k*d)
  have hT : T.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd, ⟨0, by simp⟩⟩⟩
  let e := T.max' hT
  have hem : e ∈ T := Finset.max'_mem T hT
  obtain ⟨heS, ⟨k,hk⟩⟩ := Finset.mem_filter.mp hem
  refine ⟨e, heS, ⟨k,hk⟩, ?_⟩
  intro h4
  have h4T : 4*e ∈ T := Finset.mem_filter.mpr ⟨h4, ⟨k+1, by rw [hk,pow_succ]; ring⟩⟩
  have hle : 4*e ≤ e := Finset.le_max' T (4*e) h4T
  have hp := hpos e heS
  linarith

/-- A positive spectrum containing a planar four-site Gram sextuple has two terminals. -/
theorem two_terminals (S : Finset ℝ) (hpos : ∀ x ∈ S, 0 < x)
    (A B C D E F : ℝ) (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (hD : D ∈ S) (hE : E ∈ S) (hF : F ∈ S) (hg : gram A B C D E F = 0) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ 4*x ∉ S ∧ 4*y ∉ S := by
  obtain ⟨x,hx,_,hxt⟩ := finite_terminal S hpos A hA
  by_contra hn
  have hu : ∀ e ∈ S, 4*e ∉ S → e = x := by
    intro e he het
    by_contra hne
    exact hn ⟨x,hx,e,he,Ne.symm hne,hxt,het⟩
  have hreach : ∀ d ∈ S, ∃ k : ℕ, x = 4^k*d := by
    intro d hd
    obtain ⟨e,he,⟨k,hk⟩,het⟩ := finite_terminal S hpos d hd
    exact ⟨k,(hu e he het).symm.trans hk⟩
  obtain ⟨a,ha⟩ := hreach A hA
  obtain ⟨b,hb⟩ := hreach B hB
  obtain ⟨c,hc⟩ := hreach C hC
  obtain ⟨d,hd⟩ := hreach D hD
  obtain ⟨e,he⟩ := hreach E hE
  obtain ⟨f,hf⟩ := hreach F hF
  exact common_endpoint_impossible x A B C D E F (ne_of_gt (hpos x hx)) a b c d e f ha hb hc hd he hf hg

/-- If a neighborhood meets two disjoint opposite-pair slots, never both
members of either pair, then it has at most two elements. Distinctness of
the slots is not needed. -/
theorem two_slots_card {α : Type*} [DecidableEq α] (S : Finset α)
    (a b c d : α) (hcover : ∀ x ∈ S, x=a ∨ x=b ∨ x=c ∨ x=d)
    (hab : ¬ (a ∈ S ∧ b ∈ S)) (hcd : ¬ (c ∈ S ∧ d ∈ S)) :
    S.card ≤ 2 := by
  let A := if a ∈ S then a else b
  let C := if c ∈ S then c else d
  have hsub : S ⊆ ({A,C} : Finset α) := by
    intro x hx
    rcases hcover x hx with rfl | rfl | rfl | rfl
    · simp [A,hx]
    · have hn : a ∉ S := fun ha => hab ⟨ha,hx⟩
      simp [A,hn]
    · simp [C,hx]
    · have hn : c ∉ S := fun hc => hcd ⟨hc,hx⟩
      simp [C,hn]
  calc
    S.card ≤ ({A,C} : Finset α).card := Finset.card_le_card hsub
    _ ≤ 2 := by by_cases h : A=C <;> simp [h]

/-- A finite degree sum is at most twice the number of vertices
when the individual degrees are at most two. -/
theorem degree_two_rare {α : Type*} (S : Finset α) (degree : α → ℕ) (m : ℕ)
    (hdeg : ∀ x ∈ S, degree x ≤ 2)
    (hsum : ∑ x ∈ S, degree x = 2*m) : m ≤ S.card := by
  have hh : (∑ x ∈ S, degree x) ≤ ∑ _x ∈ S, (2:ℕ) :=
    Finset.sum_le_sum hdeg
  rw [hsum] at hh
  simp at hh
  omega

end Erdos132.DoublingTerminal
#print axioms Erdos132.DoublingTerminal.planar_gram
#print axioms Erdos132.DoublingTerminal.map_gram
#print axioms Erdos132.DoublingTerminal.gram_scale
#print axioms Erdos132.DoublingTerminal.powers4_gram_ne_zero
#print axioms Erdos132.DoublingTerminal.scaled_powers4_gram_ne_zero
#print axioms Erdos132.DoublingTerminal.rescale_power
#print axioms Erdos132.DoublingTerminal.common_endpoint_impossible
#print axioms Erdos132.DoublingTerminal.finite_terminal
#print axioms Erdos132.DoublingTerminal.two_terminals
#print axioms Erdos132.DoublingTerminal.two_slots_card
#print axioms Erdos132.DoublingTerminal.degree_two_rare
