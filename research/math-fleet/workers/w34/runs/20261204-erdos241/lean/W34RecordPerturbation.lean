import W34LateRecords

/-! # Binary perturbations of exact record maximizers

For every binary labeling of the marks that leaves 1 fixed and moves N
down by one, two original triples have distinct sums whose difference is
exactly their difference of label totals. This couples the three smallest
nonzero triple-sum lags for every possible labeling. -/

namespace W34RecordPerturbation

open W34B3 W34Maximum W34UpstreamBridge W34FiniteRecords W34LateRecords
open W34SeparatedRoot W34SpreadReduction

def TripleIn (A : Finset ℕ) (u : Multiset ℕ) : Prop :=
  u.card = 3 ∧ ∀ x ∈ u, x ∈ A

theorem no_shorter_model {K N L : ℕ} (hK : 0 < K) (hr : IsRecord K N)
    (hL : L < N) {A B : Finset ℕ} (hm : 0 < A.card)
    (ha : A.card = Erdos241.f N 3) (hcard : B.card = A.card)
    (hs : B ⊆ Finset.Icc 1 L) (hb : IsBh B 3) : False := by
  have hc := comparison hK hr hL.le hs hb
  rw [hcard, ← ha] at hc
  have hmc : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hm
  have hp : (0 : ℝ) < (A.card : ℝ)^3 := pow_pos hmc _
  have hl : (L : ℝ) < (N : ℝ) := by exact_mod_cast hL
  have hlt := mul_lt_mul_of_pos_left (add_lt_add_right hl (K : ℝ)) hp
  exact (not_lt_of_ge hc) (by simpa only [add_comm (K : ℝ)] using hlt)

theorem model_of_preserving {A : Finset ℕ} (f : ℕ → ℕ)
    (keep : ∀ {u v : Multiset ℕ}, TripleIn A u → TripleIn A v →
      (u.map f).sum = (v.map f).sum → u = v) :
    (A.image f).card = A.card ∧ IsBh (A.image f) 3 := by
  classical
  have rep (x : ℕ) (hx : x ∈ A) : TripleIn A (Multiset.replicate 3 x) := by
    refine ⟨by simp, ?_⟩
    intro y hy
    rw [(Multiset.mem_replicate.mp hy).2]
    exact hx
  have hinj : Set.InjOn f (↑A : Set ℕ) := by
    intro x hx y hy hxy
    have he := keep (rep x hx) (rep y hy) (by simp [hxy])
    have hh : x ∈ Multiset.replicate 3 x := Multiset.mem_replicate.mpr ⟨by decide, rfl⟩
    rw [he] at hh
    exact (Multiset.mem_replicate.mp hh).2
  have hb : IsBh (A.image f) 3 := by
    intro u v hcu hcv hu hv he
    obtain ⟨s, hs, hsu⟩ := multiset_lift_image A f u hu
    obtain ⟨t, ht, htv⟩ := multiset_lift_image A f v hv
    have heq := keep
      (show TripleIn A s from ⟨by simpa only [← hsu, Multiset.card_map] using hcu, hs⟩)
      (show TripleIn A t from ⟨by simpa only [← htv, Multiset.card_map] using hcv, ht⟩)
      (by simpa only [hsu, htv] using he)
    exact hsu.symm.trans ((congrArg (Multiset.map f) heq).trans htv)
  exact ⟨Finset.card_image_iff.mpr hinj, hb⟩

theorem triple_collision {K N L : ℕ} (hK : 0 < K) (hr : IsRecord K N)
    (hL : L < N) {A : Finset ℕ} (hm : 0 < A.card)
    (ha : A.card = Erdos241.f N 3) (f : ℕ → ℕ)
    (hs : A.image f ⊆ Finset.Icc 1 L) :
    ∃ u v, TripleIn A u ∧ TripleIn A v ∧ u ≠ v ∧ (u.map f).sum = (v.map f).sum := by
  classical
  by_contra hnone
  have keep {u v : Multiset ℕ} (hu : TripleIn A u) (hv : TripleIn A v)
      (he : (u.map f).sum = (v.map f).sum) : u = v := by
    by_contra hne
    exact hnone ⟨u, v, hu, hv, hne, he⟩
  obtain ⟨hcard, hb⟩ := model_of_preserving f keep
  exact no_shorter_model hK hr hL hm ha hcard hs hb

theorem sum_split (u : Multiset ℕ) (g : ℕ → ℕ) (hg : ∀ x ∈ u, g x ≤ x) :
    (u.map (fun x => x-g x)).sum + (u.map g).sum = u.sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    obtain ⟨hx, hu⟩ := Multiset.forall_mem_cons.mp hg
    have hh := ih hu
    simp only [Multiset.map_cons, Multiset.sum_cons]
    omega

theorem sum_marks_le (u : Multiset ℕ) (g : ℕ → ℕ) (hg : ∀ x ∈ u, g x ≤ 1) :
    (u.map g).sum ≤ u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    obtain ⟨hx, hu⟩ := Multiset.forall_mem_cons.mp hg
    have hh := ih hu
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

def MarkedRigid (A : Finset ℕ) (N : ℕ) : Prop :=
  ∀ g : ℕ → ℕ, (∀ x ∈ A, g x ≤ 1) → g 1 = 0 → g N = 1 →
    ∃ u v, TripleIn A u ∧ TripleIn A v ∧ u.sum ≠ v.sum ∧
      u.sum + (v.map g).sum = v.sum + (u.map g).sum ∧
      (u.map g).sum ≤ 3 ∧ (v.map g).sum ≤ 3

theorem markedRigid_of_record {K N : ℕ} (hK : 0 < K) (hr : IsRecord K N)
    (hn : 0 < N) {A : Finset ℕ} (hm : 0 < A.card)
    (ha : A.card = Erdos241.f N 3) (hs : A ⊆ Finset.Icc 1 N)
    (hb : IsBh A 3) : MarkedRigid A N := by
  intro g hg h1 hN
  let f (x : ℕ) := x-g x
  have hshort : A.image f ⊆ Finset.Icc 1 (N-1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hs hx)
    have hxg := hg x hx
    apply Finset.mem_Icc.mpr
    change 1 ≤ x-g x ∧ x-g x ≤ N-1
    constructor
    · by_cases h : x = 1
      · rw [h, h1]
      · omega
    · by_cases h : x = N
      · rw [h, hN]
      · omega
  obtain ⟨u, v, hu, hv, huv, he⟩ :=
    triple_collision hK hr (show N-1 < N by omega) hm ha f hshort
  have lemark (x : ℕ) (hx : x ∈ A) : g x ≤ x :=
    (hg x hx).trans (Finset.mem_Icc.mp (hs hx)).1
  have hs₁ := sum_split u g (fun x hx => lemark x (hu.2 x hx))
  have hs₂ := sum_split v g (fun x hx => lemark x (hv.2 x hx))
  change (u.map (fun x => x-g x)).sum = (v.map (fun x => x-g x)).sum at he
  refine ⟨u, v, hu, hv, fun h => huv (hb u v hu.1 hv.1 hu.2 hv.2 h), by omega, ?_, ?_⟩
  · exact (sum_marks_le u g (fun x hx => hg x (hu.2 x hx))).trans_eq hu.1
  · exact (sum_marks_le v g (fun x hx => hg x (hv.2 x hx))).trans_eq hv.1

theorem sum_constant (u : Multiset ℕ) (g : ℕ → ℕ) (c : ℕ)
    (hg : ∀ x ∈ u, g x = c) : (u.map g).sum = u.card*c := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    obtain ⟨hx, hu⟩ := Multiset.forall_mem_cons.mp hg
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, hx, ih hu]
    ring

/-- Two labels on the remaining support of a pair of triples after canceling
their common multiset, when the two sums differ by at most three. -/
def CloseResidual (A : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ u v, TripleIn A u ∧ TripleIn A v ∧ u.sum ≠ v.sum ∧
    u.sum ≤ v.sum + 3 ∧ v.sum ≤ u.sum + 3 ∧
    (x ∈ u-v ∨ x ∈ v-u) ∧ (y ∈ u-v ∨ y ∈ v-u)

theorem edge_crosses {A : Finset ℕ} {N : ℕ} (hr : MarkedRigid A N)
    (B : Set ℕ) (h1 : 1 ∉ B) (hN : N ∈ B) :
    ∃ x y, CloseResidual A x y ∧ x ∉ B ∧ y ∈ B := by
  classical
  let g (x : ℕ) := if x ∈ B then 1 else 0
  have gb (x : ℕ) : g x ≤ 1 := by
    dsimp only [g]
    split <;> decide
  obtain ⟨u, v, hu, hv, hne, he, hgu, hgv⟩ :=
    hr g (fun x _ => gb x) (by simp [g, h1]) (by simp [g, hN])
  let s := u-v
  let t := v-u
  let w := u ∩ v
  have hsu : s+w = u := Multiset.sub_add_inter u v
  have htv : t+w = v := by
    simpa only [t, w, Multiset.inter_comm v u] using Multiset.sub_add_inter v u
  have hcu := congrArg Multiset.card hsu
  have hcv := congrArg Multiset.card htv
  simp only [Multiset.card_add, hu.1, hv.1] at hcu hcv
  have heq : s.card = t.card := by omega
  have hmu := congrArg (fun m : Multiset ℕ => (m.map g).sum) hsu
  have hmv := congrArg (fun m : Multiset ℕ => (m.map g).sum) htv
  simp only [Multiset.map_add, Multiset.sum_add] at hmu hmv
  have bad (c : ℕ) (h : ∀ x, (x ∈ s ∨ x ∈ t) → g x = c) : False := by
    have h₁ := sum_constant s g c (fun x hx => h x (Or.inl hx))
    have h₂ := sum_constant t g c (fun x hx => h x (Or.inr hx))
    rw [h₁, heq] at hmu
    rw [h₂] at hmv
    omega
  have hout : ∃ x, (x ∈ s ∨ x ∈ t) ∧ x ∉ B := by
    by_contra h
    apply bad 1
    intro x hx
    by_cases hB : x ∈ B
    · simp [g, hB]
    · exact False.elim (h ⟨x, hx, hB⟩)
  have hin : ∃ x, (x ∈ s ∨ x ∈ t) ∧ x ∈ B := by
    by_contra h
    apply bad 0
    intro x hx
    by_cases hB : x ∈ B
    · exact False.elim (h ⟨x, hx, hB⟩)
    · simp [g, hB]
  obtain ⟨x, hx, hxo⟩ := hout
  obtain ⟨y, hy, hyi⟩ := hin
  exact ⟨x, y, ⟨u, v, hu, hv, hne, by omega, by omega, hx, hy⟩, hxo, hyi⟩

theorem endpoints_connected {A : Finset ℕ} {N : ℕ} (hr : MarkedRigid A N) :
    Relation.ReflTransGen (CloseResidual A) 1 N := by
  classical
  by_contra hn
  let B : Set ℕ := {x | ¬Relation.ReflTransGen (CloseResidual A) 1 x}
  have h1 : 1 ∉ B := fun h => h Relation.ReflTransGen.refl
  obtain ⟨x, y, hxy, hx, hy⟩ := edge_crosses hr B h1 hn
  change ¬¬Relation.ReflTransGen (CloseResidual A) 1 x at hx
  exact hy ((not_not.mp hx).tail hxy)

theorem half_sum (u : Multiset ℕ) :
    u.sum + 2*u.card =
      2*(u.map (fun x => x/2+1)).sum + (u.map (fun x => x%2)).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

/-- Each selection of at least four-fifths of the labels has a close collision.
In particular a cover of every residual collision must use more than one-fifth
of the labels. A maximal family of disjoint residual witnesses uses at most
six labels per witness. -/
theorem half_record_obstruction {K N : ℕ} (hK : 0 < K) (hr : IsRecord K N)
    (hlate : 200*K ≤ N) {A B : Finset ℕ} (hm : 0 < A.card)
    (ha : A.card = Erdos241.f N 3) (hs : A ⊆ Finset.Icc 1 N)
    (hb : IsBh A 3) (hBA : B ⊆ A) (hlarge : 4*A.card ≤ 5*B.card) :
    ∃ u v, TripleIn B u ∧ TripleIn B v ∧ u.sum ≠ v.sum ∧
      u.sum ≤ v.sum+3 ∧ v.sum ≤ u.sum+3 := by
  classical
  by_contra hnone
  let f (x : ℕ) := x/2+1
  let L := N/2+1
  have hsub : B.image f ⊆ Finset.Icc 1 L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hh := (Finset.mem_Icc.mp (hs (hBA hx))).2
    apply Finset.mem_Icc.mpr
    change 1 ≤ x/2+1 ∧ x/2+1 ≤ N/2+1
    omega
  have keep {u v : Multiset ℕ} (hu : TripleIn B u) (hv : TripleIn B v)
      (he : (u.map f).sum = (v.map f).sum) : u = v := by
    have hmod (w : Multiset ℕ) (hw : TripleIn B w) : (w.map (fun x => x%2)).sum ≤ 3 :=
      (sum_marks_le w _ (fun x _ => by omega)).trans_eq hw.1
    have hmu := hmod u hu
    have hmv := hmod v hv
    have hsu := half_sum u
    have hsv := half_sum v
    rw [hu.1] at hsu
    rw [hv.1] at hsv
    change (u.map (fun x => x/2+1)).sum = (v.map (fun x => x/2+1)).sum at he
    have hclose₁ : u.sum ≤ v.sum+3 := by omega
    have hclose₂ : v.sum ≤ u.sum+3 := by omega
    apply hb u v hu.1 hv.1 (fun x hx => hBA (hu.2 x hx)) (fun x hx => hBA (hv.2 x hx))
    by_contra hne
    exact hnone ⟨u, v, hu, hv, hne, hclose₁, hclose₂⟩
  obtain ⟨hcard, hB⟩ := model_of_preserving f keep
  have hL : L ≤ N := by dsimp [L]; omega
  have hc := comparison hK hr hL hsub hB
  rw [hcard, ← ha] at hc
  have hlen : 125*(L+K) < 64*(N+K) := by dsimp [L]; omega
  have hlen' : 125*((L : ℝ)+K) < 64*((N : ℝ)+K) := by exact_mod_cast hlen
  have hm' : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hm
  have hcoeff := mul_lt_mul_of_pos_left hlen' (pow_pos hm' 3)
  have hlarge' : 4*(A.card : ℝ) ≤ 5*(B.card : ℝ) := by exact_mod_cast hlarge
  have hcube := pow_le_pow_left₀ (show 0 ≤ 4*(A.card : ℝ) by positivity) hlarge' 3
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsize := mul_le_mul_of_nonneg_right hcube (show 0 ≤ (N : ℝ)+K by positivity)
  nlinarith only [hc, hcoeff, hsize]

def LargeSubsetsHaveCloseTriples (A : Finset ℕ) : Prop :=
  ∀ B ⊆ A, 4*A.card ≤ 5*B.card → ∃ u v, TripleIn B u ∧ TripleIn B v ∧
    u.sum ≠ v.sum ∧ u.sum ≤ v.sum+3 ∧ v.sum ≤ u.sum+3

def MarkedUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, ∃ K : ℕ, T ≤ K ∧ 0 < K ∧ ∀ N, IsRecord K N →
    200*K ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsBh A 3 →
      A.card = Erdos241.f N 3 → N ≤ A.card^3 → Spread A → Separated A N →
      MarkedRigid A N → LargeSubsetsHaveCloseTriples A → score K N ≤ 1+ε

theorem markedUpper_iff_lateUpper : MarkedUpper ↔ LateUpper := by
  constructor
  · intro h ε he T
    obtain ⟨K, hT, hK, h⟩ := h ε he T
    refine ⟨K, hT, hK, ?_⟩
    intro N hr hN A hs hb ha hd hsp hsep
    have hn : 0 < N := by omega
    have hm : 0 < A.card := by
      by_contra! hz
      have hzero : A.card = 0 := by omega
      simp only [hzero, zero_pow (by decide : 3 ≠ 0)] at hd
      omega
    exact h N hr hN A hs hb ha hd hsp hsep
      (markedRigid_of_record hK hr hn hm ha hs hb)
      (fun _ hBA hlarge => half_record_obstruction hK hr hN hm ha hs hb hBA hlarge)
  · intro h ε he T
    obtain ⟨K, hT, hK, h⟩ := h ε he T
    exact ⟨K, hT, hK, fun N hr hN A hs hb ha hd hsp hsep _ _ =>
      h N hr hN A hs hb ha hd hsp hsep⟩

theorem root_iff_markedUpper : (type_of% @Erdos241.erdos_241) ↔ MarkedUpper :=
  root_iff_lateUpper.trans markedUpper_iff_lateUpper.symm

end W34RecordPerturbation
