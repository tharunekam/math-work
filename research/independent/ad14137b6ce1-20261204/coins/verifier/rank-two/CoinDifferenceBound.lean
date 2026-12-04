import OMAStatements.S_mo_489584

namespace IndependentCoins489584.RankTwo

open OMA.S_mo_489584

/-- Two different two-coin payments of a positive amount force that amount
to be a denomination in any system with unique shortest payments. -/
theorem two_payments_force_coin {S : Set ℕ} (hu : UniqueSSR S)
    {a b u v : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hu' : u ∈ S) (hv : v ∈ S)
    (positive : 0 < a+b) (same : a+b = u+v) (au : a ≠ u) (av : a ≠ v) :
    a+b ∈ S := by
  let A : Multiset ℕ := a ::ₘ {b}
  let B : Multiset ℕ := u ::ₘ {v}
  have repA : IsRep S (a+b) A := by
    refine ⟨?_,by simp [A]⟩
    intro t ht
    simp only [A,Multiset.mem_cons,Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have repB : IsRep S (a+b) B := by
    refine ⟨?_,by simpa [B] using same.symm⟩
    intro t ht
    simp only [B,Multiset.mem_cons,Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have ac : A.card=2 := by simp [A]
  have bc : B.card=2 := by simp [B]
  have different : A ≠ B := by
    intro eq
    have mem : a ∈ A := by simp [A]
    rw [eq] at mem
    simpa [B,au,av] using mem
  obtain ⟨R,hr,hmin,huniq⟩ := hu (a+b) positive
  have bound := hmin A repA
  have nz : R.card ≠ 0 := by
    intro z
    have zr := Multiset.card_eq_zero.mp z
    have sm := hr.2
    rw [zr,Multiset.sum_zero] at sm
    omega
  have ne2 : R.card ≠ 2 := by
    intro eq
    exact different ((huniq A repA (ac.trans eq.symm)).trans (huniq B repB (bc.trans eq.symm)).symm)
  obtain ⟨r,h⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
  have mem := hr.1 r (by simp [h])
  have sm := hr.2
  rw [h,Multiset.sum_singleton] at sm
  exact sm ▸ mem

/-- Three ordered lower endpoints of pairs at difference d generate the
next endpoint in an entire progression with increment a+b+d. -/
private theorem next_pair {S : Set ℕ} (hp : ∀ x ∈ S, 0<x)
    (hu : UniqueSSR S) {a b c d : ℕ} (hd : 0<d) (hab : a<b) (hbc : b<c)
    (ha : a∈S ∧ a+d∈S) (hb : b∈S ∧ b+d∈S) (hc : c∈S ∧ c+d∈S) :
    (c+(a+b+d) ∈ S) ∧ (c+(a+b+d)+d ∈ S) := by
  have ap := hp a ha.1
  have ab := two_payments_force_coin hu hb.2 ha.1 ha.2 hb.1
    (by omega) (by omega) (by omega) (by omega)
  have ac := two_payments_force_coin hu hc.2 ha.1 ha.2 hc.1
    (by omega) (by omega) (by omega) (by omega)
  have one := two_payments_force_coin hu ac hb.1 ab hc.1
    (by omega) (by omega) (by omega) (by omega)
  have two := two_payments_force_coin hu ac hb.2 ab hc.2
    (by omega) (by omega) (by omega) (by omega)
  convert And.intro one two using 2 <;> omega

/-- A full progression of denominations with positive step rules out
the registered unbounded-successor-gap hypothesis. -/
theorem no_coin_progression {S : Set ℕ}
    (gap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    (c q : ℕ) (hq : 0<q) (ray : ∀ t : ℕ, c+t*q ∈ S) : False := by
  obtain ⟨a,_,skip⟩ := gap (c+q)
  have hm := Nat.mod_lt a hq
  have div := Nat.mod_add_div a q
  rw [Nat.mul_comm q (a/q)] at div
  have mem := ray (a/q+1)
  rw [Nat.add_mul,Nat.one_mul] at mem
  have bad := skip _ mem (by omega)
  omega

/-- There are no three increasing lower endpoints for pairs of coins at
a common positive difference. No successor-growth assumption is needed. -/
theorem no_three_difference_pairs {S : Set ℕ} (hp : ∀ x∈S, 0<x)
    (gap : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c) (hu : UniqueSSR S)
    {a b c d : ℕ} (hd : 0<d) (hab : a<b) (hbc : b<c)
    (ha : a∈S ∧ a+d∈S) (hb : b∈S ∧ b+d∈S) (hc : c∈S ∧ c+d∈S) : False := by
  let q := a+b+d
  have ray (t : ℕ) : c+t*q∈S ∧ c+t*q+d∈S := by
    induction t with
    | zero => simpa using hc
    | succ t ih =>
      have step := next_pair hp hu hd hab (show b<c+t*q by omega) ha hb ih
      simpa only [Nat.succ_mul,Nat.add_assoc,q] using step
  exact no_coin_progression gap c q (by dsimp [q]; omega) (fun t => (ray t).1)

/-- The finite-fiber bound needed by the corridor bin counts. -/
theorem difference_card_le_two {S : Set ℕ} (hp : ∀ x∈S, 0<x)
    (gap : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c) (hu : UniqueSSR S)
    {d : ℕ} (hd : 0<d) (F : Finset ℕ) (hF : ∀ x∈F, x∈S ∧ x+d∈S) :
    F.card ≤ 2 := by
  by_contra bad
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp (show 2<F.card by omega)
  have no (i j k : ℕ) (hi : i∈F) (hj : j∈F) (hk : k∈F) (ij : i<j) (jk : j<k) : False :=
    no_three_difference_pairs hp gap hu hd ij jk (hF i hi) (hF j hj) (hF k hk)
  rcases lt_or_gt_of_ne ab with h | h <;> rcases lt_or_gt_of_ne ac with h' | h' <;>
    rcases lt_or_gt_of_ne bc with h'' | h''
  all_goals first
    | exact no a b c ha hb hc (by omega) (by omega)
    | exact no a c b ha hc hb (by omega) (by omega)
    | exact no b a c hb ha hc (by omega) (by omega)
    | exact no b c a hb hc ha (by omega) (by omega)
    | exact no c a b hc ha hb (by omega) (by omega)
    | exact no c b a hc hb ha (by omega) (by omega)

end IndependentCoins489584.RankTwo

#print axioms IndependentCoins489584.RankTwo.difference_card_le_two
#print axioms IndependentCoins489584.RankTwo.no_coin_progression
