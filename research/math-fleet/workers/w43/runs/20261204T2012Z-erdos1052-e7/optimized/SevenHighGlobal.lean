import SevenHighEnvelope

/-! Modulus-1155 finite-window endpoint envelope, for the exact High context.
The table and local mod-three potential each satisfy the prime edge bound.
The candidate maximum is necessary because the table is not monotone in the
prime label. This is a development module for a stronger arithmetic checker. -/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenHigh SevenHighStrong SevenCandidateWindow

namespace SevenHighGlobal

def β (q : ℕ) : ℚ := min (SevenResidueTableSound.weight q) (SevenModThreePotential.weight q)

theorem lower {q : ℕ} (hq : 2 ≤ q) : 1 + 1/(q : ℚ) ≤ β q :=
  le_min (SevenResidueTableSound.weight_bounds hq).1 (SevenModThreePotential.weight_bounds hq).1

theorem one_le {q : ℕ} (hq : 2 ≤ q) : 1 ≤ β q := by
  have h : (0 : ℚ) ≤ 1/(q : ℚ) := by positivity
  linarith [lower hq]

theorem upper {q : ℕ} (hq : 2 ≤ q) : β q ≤ pathWeight q :=
  (min_le_left _ _).trans (SevenResidueTableSound.weight_bounds hq).2

theorem step {q p : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p+1) :
    (1 + 1/(q : ℚ)) * β p ≤ β q :=
  SevenResiduePotential.min_preserves_step (by positivity)
    (SevenResidueTableSound.weight_step hq h5 hp hp2 hd)
    (SevenModThreePotential.weight_step hq (by omega) hp hp2 hd)

def anchorW (xs : List ℕ) (V c : ℕ) : ℚ :=
  envelope (pathWeight V) β (xs.filter (fun p => (p+1)%c == 0))

def threeW (xs O : List ℕ) (V : ℕ) : ℚ :=
  envelope (SevenModThreePotential.threeWeight V) β
    (xs.filter (fun p => noOpen O p && (p+1)%3 == 0))

def twoCandidates (xs O : List ℕ) : List ℕ :=
  xs.filter (fun p => noOpen O p && (p+1)%3 != 0)

def C4 (V : ℕ) : ℚ := 3*((V : ℚ)+1)/(3*(V : ℚ)-5)

def twoW (xs O : List ℕ) (V : ℕ) : ℚ :=
  min (C4 (twoCut xs O V)) ((∏ q ∈ (twoCandidates xs O).toFinset, β q) * C4 V)

def remaining (X : List ℕ) (L V : ℕ) : ℚ :=
  let xs := possibleRoots X L V
  let O := opens X
  (∏ c ∈ O.toFinset, anchorW xs V c) * (threeW xs O V)^threeCapacity X * twoW xs O V

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ}
    (C : Ctx P m) (st : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    (∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p : ℚ))) ≤ remaining X L V := by
  classical
  let xs := possibleRoots X L V
  let O := opens X
  have hV5 := hL.trans hV
  have hV2 : 2 ≤ V := by omega
  have hxs : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have capA (c : ℕ) : 1 ≤ anchorW xs V c :=
    (pathWeight_one hV2).trans (fallback_le _ _ _)
  have cap3 : 1 ≤ threeW xs O V :=
    (SevenModThreePotential.threeWeight_one hV2).trans (fallback_le _ _ _)
  change _ ≤ (∏ c ∈ O.toFinset, anchorW xs V c) * (threeW xs O V)^threeCapacity X * twoW xs O V
  apply SevenHighEnvelope.root_mass C st β (anchorW xs V) (threeW xs O V) (twoW xs O V)
  · exact fun q hq => lower (C.hP q hq).1.two_le
  · intro c hc p hp hc3 hd
    have hc2 := (C.hP c hc).2
    have hcPrime := (C.hP c hc).1
    have h5 : 5 ≤ c := by
      by_contra! hlt
      interval_cases c <;> first | exact hc2 rfl | exact hc3 rfl | exact (by decide : ¬ Nat.Prime _) hcPrime
    exact step hcPrime h5 (C.hP p hp).1 (C.hP p hp).2 hd
  · exact fun c _ => capA c
  · exact cap3
  · intro q hq hx hsrc c _ hd
    apply finite_or_tail (V := V)
    · intro hsmall
      exact List.mem_filter.mpr ⟨root_mem C st hq hx hsrc hsmall, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩
    · intro hlarge
      exact (upper (C.hP q hq).1.two_le).trans (B_anti hV2 hlarge)
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply finite_or_tail (V := V)
    · intro hsmall
      apply List.mem_filter.mpr
      refine ⟨root_mem C st hq hx hsrc hsmall, ?_⟩
      simp only [O, closed_filter C st h3, Nat.mod_eq_zero_of_dvd hd, beq_self_eq_true, Bool.and_self]
    · intro hlarge
      have hb : β q ≤ SevenModThreePotential.weight q := min_le_right _ _
      rw [SevenModThreePotential.weight_eq_three_of_dvd hd] at hb
      exact hb.trans (SevenModThreePotential.threeWeight_anti hV2 hlarge)
  · intro Q hQP hQX hpow
    have hno : ∀ q ∈ Q, ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro q hq c hc hc2 hd
      obtain ⟨k,hk⟩ := hpow q hq
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsource : ∀ q ∈ Q, fromPrefix X q := fun q hq c hc hc2 _ hd => (hno q hq c hc hc2 hd).elim
    have hfilter : ∀ q ∈ Q, (noOpen O q && (q+1)%3 != 0) = true := by
      intro q hq
      have h3 : (q+1)%3 ≠ 0 := fun hz => hno q hq 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
      simp [O, closed_filter C st (fun c hc hc2 hd => (hno q hq c hc hc2 hd).elim), h3]
    have hS : ∀ q ∈ Q, q < V → q ∈ (twoCandidates xs O).toFinset := by
      intro q hq hlt
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨root_mem C st (hQP hq) (hQX q hq) (hsource q hq) hlt, hfilter q hq⟩)
    have hp : ∀ q ∈ Q, q.Prime := fun q hq => (C.hP q (hQP hq)).1
    have h3 : ∀ q ∈ Q, q ≠ 3 := fun q hq he => st.2.2.1 3 (by simp) (he ▸ hQP hq)
    have hcap : 5 ≤ twoCut xs O V := first_ge hV5 hxs
    have hqcap : ∀ q ∈ Q, twoCut xs O V ≤ q := fun q hq =>
      first_bound_of_root C st (hQP hq) (hQX q hq) (hsource q hq) (hfilter q hq)
    apply le_min
    · refine (Finset.prod_le_prod (fun q hq => zero_le_one.trans (one_le (hp q hq).two_le))
        (fun q hq => upper (hp q hq).two_le)).trans ?_
      exact SevenMersenneTail.mersenne_tail_bound Q _ (by omega) hqcap hp h3 hpow
    · apply mersenne_window_product (by omega) hS _
        (fun q hq => zero_le_one.trans (one_le (hp q hq).two_le))
        (fun q hq _ => upper (hp q hq).two_le) hp h3 hpow
      intro q hq
      have hs := (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
      exact one_le ((by decide : 2 ≤ 5).trans (hxs q hs))

end SevenHighGlobal

#print axioms SevenHighGlobal.cut_mass
