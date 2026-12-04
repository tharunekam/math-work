import SavageStatement

open OMA.S_mo_455291

namespace SavageGoProof

variable {w h : ℕ}

def Near (p : Point w h) (H : Stones w h) : Prop := ∃ r ∈ H, adjacent p r

instance (p : Point w h) (H : Stones w h) : Decidable (Near p H) :=
  inferInstanceAs (Decidable (∃ r ∈ H, adjacent p r))

def grow (S X : Stones w h) : Stones w h :=
  X ∪ S.filter (fun q => ∃ r ∈ X, adjacent r q)

private theorem grow_self (S X : Stones w h) : X ⊆ grow S X :=
  Finset.subset_union_left

private theorem grow_mono (S : Stones w h) {X Y : Stones w h} (hXY : X ⊆ Y) :
    grow S X ⊆ grow S Y := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact Finset.mem_union_left _ (hXY hq)
  · rcases Finset.mem_filter.mp hq with ⟨hs, r, hr, ha⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, r, hXY hr, ha⟩)

def expand (S X : Stones w h) : ℕ → Stones w h
  | 0 => X
  | n+1 => grow S (expand S X n)

private theorem expand_succ_start (S X : Stones w h) (n : ℕ) :
    expand S X (n+1) = expand S (grow S X) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (grow S) ih

private theorem expand_eq_iterate (S X : Stones w h) (n : ℕ) :
    expand S X n = (grow S)^[n] X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [expand_succ_start, ih]
    rfl

theorem groupAt_eq_expand (S : Stones w h) (p : Point w h) :
    groupAt S p = expand S {p} (w*h) := (expand_eq_iterate S {p} (w*h)).symm

private theorem expand_mono_seed (S : Stones w h) {X Y : Stones w h} (hXY : X ⊆ Y)
    (n : ℕ) : expand S X n ⊆ expand S Y n := by
  induction n with
  | zero => exact hXY
  | succ n ih => exact grow_mono S ih

private theorem expand_mono_time (S X : Stones w h) {i j : ℕ} (hij : i ≤ j) :
    expand S X i ⊆ expand S X j := by
  induction hij with
  | refl => exact fun _ h => h
  | step _ ih => exact Finset.Subset.trans ih (grow_self _ _)

theorem groupAt_self {S : Stones w h} (p : Point w h) : p ∈ groupAt S p := by
  rw [groupAt_eq_expand]
  exact expand_mono_time S {p} (Nat.zero_le (w*h)) (by simp [expand])

theorem groupAt_subset_of_closed {S D : Stones w h} {p : Point w h} (hp : p ∈ D)
    (hclosed : ∀ q ∈ D, ∀ r ∈ S, adjacent q r → r ∈ D) : groupAt S p ⊆ D := by
  rw [groupAt_eq_expand]
  suffices ∀ n : ℕ, expand S {p} n ⊆ D from this _
  intro n
  induction n with
  | zero => simpa [expand] using hp
  | succ n ih =>
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · exact ih hr
    · rcases Finset.mem_filter.mp hr with ⟨hs, q, hq, ha⟩
      exact hclosed q (ih hq) r hs ha

theorem groupAt_subset {S : Stones w h} {p : Point w h} (hp : p ∈ S) :
    groupAt S p ⊆ S :=
  groupAt_subset_of_closed hp (fun _ _ _ hr _ => hr)

private theorem card_growth_or_fixed (S : Stones w h) (p : Point w h) (n : ℕ) :
    n+1 ≤ (expand S {p} n).card ∨
      grow S (expand S {p} n) = expand S {p} n := by
  induction n with
  | zero => exact Or.inl (by simp [expand])
  | succ n ih =>
    by_cases hh : grow S (expand S {p} n) = expand S {p} n
    · exact Or.inr (by simpa only [expand, hh])
    · have hsize := ih.resolve_right hh
      have hlt : expand S {p} n ⊂ grow S (expand S {p} n) :=
        lt_of_le_of_ne (grow_self _ _) (Ne.symm hh)
      have hc := Finset.card_lt_card hlt
      exact Or.inl (by change n+1+1 ≤ (grow S (expand S {p} n)).card; omega)

theorem groupAt_closed {S : Stones w h} {p q r : Point w h} (hp : p ∈ S)
    (hq : q ∈ groupAt S p) (hr : r ∈ S) (ha : adjacent q r) : r ∈ groupAt S p := by
  rw [groupAt_eq_expand] at hq ⊢
  have hbound : (expand S {p} (w*h)).card ≤ w*h := by
    simpa [Fintype.card_prod] using Finset.card_le_univ (expand S {p} (w*h))
  have hf := (card_growth_or_fixed S p (w*h)).resolve_left (by omega)
  rw [← hf]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, q, hq, ha⟩)

def liveStage (S H : Stones w h) : ℕ → Stones w h
  | 0 => S.filter (fun p => Near p H)
  | n+1 => S.filter (fun p => Near p H ∨ Near p (liveStage S H n))

private theorem liveStage_path {S H : Stones w h} {n : ℕ} {p : Point w h}
    (hp : p ∈ liveStage S H n) : ∃ q ∈ expand S {p} n, Near q H := by
  induction n generalizing p with
  | zero =>
    obtain ⟨_, hnear⟩ := Finset.mem_filter.mp hp
    exact ⟨p, by simp [expand], hnear⟩
  | succ n ih =>
    obtain ⟨_, hnear | hnext⟩ := Finset.mem_filter.mp hp
    · exact ⟨p, expand_mono_time S {p} (Nat.zero_le (n+1)) (by simp [expand]), hnear⟩
    · obtain ⟨r, hr, ha⟩ := hnext
      obtain ⟨q, hq, hlib⟩ := ih hr
      have hrs : r ∈ S := by
        cases n <;> exact (Finset.mem_filter.mp hr).1
      have hseed : ({r} : Stones w h) ⊆ grow S {p} := by
        apply Finset.singleton_subset_iff.mpr
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrs, p, by simp, ha⟩)
      rw [expand_succ_start]
      exact ⟨q, expand_mono_seed S hseed n hq, hlib⟩

theorem bounded_eq_of_certificate {S H D : Stones w h} {n : ℕ}
    (hn : n ≤ w*h) (hsub : D ⊆ S)
    (hclosed : ∀ p ∈ D, ∀ q ∈ S, adjacent p q → q ∈ D)
    (hnolib : ∀ p ∈ D, ¬ Near p H)
    (hlive : S \ D ⊆ liveStage S H n) : bounded S H = D := by
  ext p
  constructor
  · intro hp
    obtain ⟨hs, hdead⟩ := Finset.mem_filter.mp hp
    by_contra hd
    obtain ⟨q, hq, hlib⟩ := liveStage_path (hlive (Finset.mem_sdiff.mpr ⟨hs, hd⟩))
    apply hdead
    refine ⟨q, ?_, hlib⟩
    rw [groupAt_eq_expand]
    exact expand_mono_time S {p} hn hq
  · intro hd
    apply Finset.mem_filter.mpr
    refine ⟨hsub hd, ?_⟩
    rintro ⟨q, hq, hnear⟩
    exact hnolib q (groupAt_subset_of_closed hd hclosed hq) hnear

theorem plays_of_full {s : Position w h} {m : Stones w h}
    (hlegal : legalPlacement s m) (hfull : m.card = s.allowance)
    (hcont : captured s m = ∅ ∨ (enemy s \ captured s m).Nonempty) : plays s m :=
  ⟨hlegal, fun _ hh => hh.2.1.trans hfull.ge, hcont⟩

end SavageGoProof

namespace SavageGoProof

variable {w h : ℕ}

theorem guard_disjoint_bounded {E F G W m : Stones w h} {n : ℕ}
    (hn : n ≤ w*h) (hw : W ⊆ F) (hsize : m.card < W.card)
    (hlive : ∀ r ∈ W, G ⊆ liveStage E {r} n) :
    Disjoint G (bounded E (F \ m)) := by
  classical
  obtain ⟨r, hr, hnot⟩ : ∃ r ∈ W, r ∉ m := by
    by_contra! hs
    exact (Nat.not_le_of_gt hsize) (Finset.card_le_card hs)
  apply Finset.disjoint_left.mpr
  intro p hp hdead
  obtain ⟨q, hq, v, hv, ha⟩ := liveStage_path (hlive r hr hp)
  have hvr : v = r := Finset.mem_singleton.mp hv
  subst v
  apply (Finset.mem_filter.mp hdead).2
  refine ⟨q, ?_, r, Finset.mem_sdiff.mpr ⟨hw hr, hnot⟩, ha⟩
  rw [groupAt_eq_expand]
  exact expand_mono_time E {p} hn hq

private theorem free_avoids_own {s : Position w h} {p : Point w h}
    (hf : p ∈ free s) : p ∉ own s := by
  have hh := (Finset.mem_sdiff.mp hf).2
  cases ht : s.blackToMove with
  | false =>
    intro ho
    exact hh (Finset.mem_union_right _ (by simpa [own, ht] using ho))
  | true =>
    intro ho
    exact hh (Finset.mem_union_left _ (by simpa [own, ht] using ho))

private theorem free_avoids_enemy {s : Position w h} {p : Point w h}
    (hf : p ∈ free s) : p ∉ enemy s := by
  have hh := (Finset.mem_sdiff.mp hf).2
  cases ht : s.blackToMove with
  | false =>
    intro he
    exact hh (Finset.mem_union_left _ (by simpa [enemy, ht] using he))
  | true =>
    intro he
    exact hh (Finset.mem_union_right _ (by simpa [enemy, ht] using he))

theorem legal_subset_of_traps {s : Position w h} {allowed safeStones : Stones w h}
    (hsep : Disjoint (own s) (enemy s)) (hP : safeStones ⊆ enemy s)
    (hguard : ∀ m : Stones w h, m ⊆ free s → m.card ≤ s.allowance →
      Disjoint safeStones (captured s m))
    (htrap : ∀ z ∈ free s, z ∉ allowed → ∃ D : Stones w h, z ∈ D ∧
      D ⊆ own s ∪ {z} ∧ ∀ u ∈ D, ∀ v : Point w h, adjacent u v → v ∈ D ∨ v ∈ safeStones)
    {m : Stones w h} (hlegal : legalPlacement s m) : m ⊆ allowed := by
  classical
  intro z hz
  by_contra hbad
  obtain ⟨D,hzD,hD,hrim⟩ := htrap z (hlegal.1 hz) hbad
  have hfriendly : D ⊆ own s ∪ m := by
    intro p hp
    rcases Finset.mem_union.mp (hD hp) with ho | hsingle
    · exact Finset.mem_union_left _ ho
    · have heq : p = z := Finset.mem_singleton.mp hsingle
      exact Finset.mem_union_right _ (heq ▸ hz)
  have henemy : ∀ p ∈ own s ∪ m, p ∉ enemy s := by
    intro p hp
    rcases Finset.mem_union.mp hp with ho | hm
    · exact Finset.disjoint_left.mp hsep ho
    · exact free_avoids_enemy (hlegal.1 hm)
  have hclosed : ∀ q ∈ D, ∀ r ∈ own s ∪ m, adjacent q r → r ∈ D := by
    intro q hq r hr ha
    exact (hrim q hq r ha).resolve_right (fun h => henemy r hr (hP h))
  have hcap : captured s m ⊆ enemy s := Finset.filter_subset _ _
  have hdead : z ∈ bounded (own s ∪ m) ((free s \ m) ∪ captured s m) := by
    apply Finset.mem_filter.mpr
    refine ⟨hfriendly hzD, ?_⟩
    rintro ⟨q,hq,v,hv,ha⟩
    have hqD := groupAt_subset_of_closed hzD hclosed hq
    rcases hrim q hqD v ha with hvD | hvP
    · rcases Finset.mem_union.mp hv with hfree | hgone
      · obtain ⟨hf, hm⟩ := Finset.mem_sdiff.mp hfree
        rcases Finset.mem_union.mp (hfriendly hvD) with ho | hvM
        · exact free_avoids_own hf ho
        · exact hm hvM
      · exact henemy v (hfriendly hvD) (hcap hgone)
    · rcases Finset.mem_union.mp hv with hfree | hgone
      · exact free_avoids_enemy (Finset.mem_sdiff.mp hfree).1 (hP hvP)
      · exact Finset.disjoint_left.mp (hguard m hlegal.1 hlegal.2.1) hvP hgone
  rw [hlegal.2.2] at hdead
  simpa using hdead

end SavageGoProof
