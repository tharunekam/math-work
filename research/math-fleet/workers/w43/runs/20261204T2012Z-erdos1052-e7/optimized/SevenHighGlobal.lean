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
      simp [O, closed_filter C st h3, Nat.mod_eq_zero_of_dvd hd]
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


/-- Conservative upper abundance at a checked cutoff. -/
def upperMass (X : List ℕ) (L V : ℕ) : ℚ :=
  (1 + 1/(2 : ℚ)^256) * (2188/2187) * ((succProd X : ℚ)/X.prod) * remaining X L V

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  decide (5 ≤ L ∧ L ≤ V ∧ upperMass X L V < 2)

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : Ctx P m)
    (st : St P X [3] L) (h : sharpOk X L V = true) : False := by
  classical
  obtain ⟨hL, hV, hlt⟩ := of_decide_eq_true h
  have hmass := cut_mass C st hL hV
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (st.1 x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨st.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ st.2.1, weight_list X hXP] at hprod
  have hbal := balance_q C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hbound : (1 + 1/(2:ℚ)^m) * (2188/2187) *
      (((succProd X : ℚ)/X.prod) * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      upperMass X L V := by
    calc
      _ ≤ (1 + 1/(2:ℚ)^256) * (2188/2187) *
          (((succProd X : ℚ)/X.prod) * remaining X L V) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by unfold upperMass; ring
  exact (not_lt_of_ge (hbal ▸ hbound)) hlt

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOk) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck) holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : (Ctx) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩

end SevenHighGlobal

#print axioms SevenHighGlobal.sharpSound
