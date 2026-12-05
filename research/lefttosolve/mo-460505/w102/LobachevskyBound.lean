import Morphism
import PencilCapacity

namespace OMA.S_mo_460505.LobachevskyBound

open PlaneIntersection

variable {S T : Type} {L : Set (Set S)} {M : Set (Set T)} {P : Set S}

/-- A line of size k, seen from a point of its plane, supplies k secants.
The Lobachevsky axiom supplies two further lines in the same pencil. -/
theorem plane_pencil_lower_bound [Finite S] (hL : IsLinearSpace L) (hh : IsLobachevsky L)
    (hP : IsPlane L P) {k : ℕ} (hk : ∀ ℓ ∈ L, ℓ.ncard = k) :
    2 ≤ k ∧ (k + 2) * (k - 1) + 1 ≤ P.ncard := by
  classical
  letI := Fintype.ofFinite S
  have hclosed := plane_isClosed hP
  have hGenerators := hP
  obtain ⟨a, b, c, hab, _, _, hnc, hdef⟩ := hGenerators
  have hgen : ({a, b, c} : Set S) ⊆ P := by
    rw [hdef]
    exact subset_hull _
  have haP := hgen (show a ∈ ({a, b, c} : Set S) by simp)
  have hbP := hgen (show b ∈ ({a, b, c} : Set S) by simp)
  have hcP := hgen (show c ∈ ({a, b, c} : Set S) by simp)
  obtain ⟨ℓ, ⟨hℓ, haℓ, hbℓ⟩, _⟩ := hL.2 a b hab
  have hcℓ : c ∉ ℓ := fun hc => hnc ⟨ℓ, hℓ,
    Set.insert_subset haℓ (Set.insert_subset hbℓ (Set.singleton_subset_iff.mpr hc))⟩
  have hℓP : ℓ ⊆ P := hclosed ℓ hℓ a haP b hbP hab haℓ hbℓ
  obtain ⟨m, hm, n, hn, hmn, hcm, hcn, hmOff, hnOff⟩ := hh P hP ℓ hℓ hℓP c ⟨hcP, hcℓ⟩
  have h2 : 2 ≤ k := by
    have hnt : ℓ.Nontrivial := ⟨a, haℓ, b, hbℓ, hab⟩
    have hc : 1 < ℓ.ncard := (Set.one_lt_ncard_iff_nontrivial (s := ℓ)).mpr hnt
    rw [hk ℓ hℓ] at hc
    omega
  have hct (t : ℓ) : c ≠ t.val := fun e => hcℓ (e.symm ▸ t.property)
  have exists_secant (t : ℓ) : ∃ E : Set S, E ∈ L ∧ c ∈ E ∧ t.val ∈ E :=
    (hL.2 c t.val (hct t)).exists
  let secant (t : ℓ) : Set S := Classical.choose (exists_secant t)
  have sec (t : ℓ) : secant t ∈ L ∧ c ∈ secant t ∧ t.val ∈ secant t :=
    Classical.choose_spec (exists_secant t)
  have in_plane (t : ℓ) : secant t ⊆ P :=
    hclosed (secant t) (sec t).1 c hcP t.val (hℓP t.property) (hct t) (sec t).2.1 (sec t).2.2
  have sec_inj : Function.Injective secant := by
    intro s t e
    apply Subtype.ext
    by_contra hst
    have ht : t.val ∈ secant s := e.symm ▸ (sec t).2.2
    have he : secant s = ℓ := (hL.2 s.val t.val hst).unique
      ⟨(sec s).1, (sec s).2.2, ht⟩ ⟨hℓ, s.property, t.property⟩
    exact hcℓ (he ▸ (sec s).2.1)
  have ne_m (t : ℓ) : secant t ≠ m := by
    intro e
    have ht : t.val ∈ m := e ▸ (sec t).2.2
    exact (hmOff ht).2 t.property
  have ne_n (t : ℓ) : secant t ≠ n := by
    intro e
    have ht : t.val ∈ n := e ▸ (sec t).2.2
    exact (hnOff ht).2 t.property
  let family : (↥ℓ ⊕ Bool) → Set S
    | .inl t => secant t
    | .inr false => m
    | .inr true => n
  have spec (i : ↥ℓ ⊕ Bool) : family i ∈ L ∧ c ∈ family i ∧ family i ⊆ P := by
    rcases i with t | b'
    · exact ⟨(sec t).1, (sec t).2.1, in_plane t⟩
    · cases b' with
      | false => exact ⟨hm, hcm, fun _ ht => (hmOff ht).1⟩
      | true => exact ⟨hn, hcn, fun _ ht => (hnOff ht).1⟩
  have distinct : Function.Injective family := by
    intro i j e
    rcases i with s | i <;> rcases j with t | j
    · exact congrArg Sum.inl (sec_inj e)
    · cases j with
      | false => exact (ne_m s e).elim
      | true => exact (ne_n s e).elim
    · cases i with
      | false => exact (ne_m t e.symm).elim
      | true => exact (ne_n t e.symm).elim
    · cases i <;> cases j
      · rfl
      · exact (hmn e).elim
      · exact (hmn e.symm).elim
      · rfl
  have size (i : ↥ℓ ⊕ Bool) : (family i).ncard = k - 1 + 1 := by
    rw [hk (family i) (spec i).1]
    omega
  have unique (i j : ↥ℓ ⊕ Bool) (w : S) (hi : w ∈ family i) (hj : w ∈ family j)
      (hw : w ≠ c) : i = j :=
    distinct ((hL.2 w c hw).unique
      ⟨(spec i).1, hi, (spec i).2.1⟩ ⟨(spec j).1, hj, (spec j).2.1⟩)
  have hbound := LobachevskyCapacity.pencil_bound hcP family (k - 1)
    (fun i => (spec i).2.1) (fun i => (spec i).2.2) size unique
  refine ⟨h2, ?_⟩
  simpa only [Fintype.card_sum, Set.fintypeCard_eq_ncard, hk ℓ hℓ, Fintype.card_bool] using hbound

/-- The registered parallel axiom and uniform line size imply the strict
size threshold for injectivity of nonconstant morphisms. -/
theorem plane_larger_than_square [Finite S] (hL : IsLinearSpace L) (hh : IsLobachevsky L)
    (hP : IsPlane L P) {k : ℕ} (hk : ∀ ℓ ∈ L, ℓ.ncard = k) : k ^ 2 < P.ncard := by
  obtain ⟨h2, hbound⟩ := plane_pencil_lower_bound hL hh hP hk
  cases k with
  | zero => omega
  | succ q =>
    have he : (q.succ + 2) * q + 1 = q.succ ^ 2 + q := by
      simp only [Nat.succ_eq_add_one]
      ring
    simp only [Nat.succ_sub_one] at hbound
    rw [he] at hbound
    have hq : 0 < q := by omega
    calc
      q.succ ^ 2 < q.succ ^ 2 + q := Nat.lt_add_of_pos_right hq
      _ ≤ P.ncard := hbound

/-- No separate numerical size assumption is needed for a finite
balanced Lobachevsky source. -/
theorem plane_morphism_dichotomy [Finite S] [Finite T]
    (hL : IsLinearSpace L) (hb : IsBalanced L) (hh : IsLobachevsky L) (hP : IsPlane L P)
    (hM : IsLinearSpace M) {f : S → T} (hf : Morphism.ClosedPreimages L M f)
    {k : ℕ} (hs : ∀ ℓ ∈ L, ℓ.ncard = k) (ht : ∀ m ∈ M, m.ncard ≤ k) :
    Set.InjOn f P ∨ ∀ a ∈ P, ∀ b ∈ P, f a = f b :=
  Morphism.injective_or_constant_on_large_plane hL hb hP hM hf
    (fun ℓ hℓ => (hs ℓ hℓ).le) ht (plane_larger_than_square hL hh hP hs)


/-- For an endomorphism, balancedness supplies the common line size. -/
theorem plane_endomorphism_dichotomy [Finite S] (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hh : IsLobachevsky L) (hP : IsPlane L P) {f : S → S} (hf : Morphism.ClosedPreimages L L f) :
    Set.InjOn f P ∨ ∀ a ∈ P, ∀ b ∈ P, f a = f b := by
  have hGenerators := hP
  obtain ⟨a, b, c, hab, _⟩ := hGenerators
  obtain ⟨ℓ, ⟨hℓ, _, _⟩, _⟩ := hL.2 a b hab
  have huniform : ∀ m ∈ L, m.ncard = ℓ.ncard := fun m hm => hb.1 m hm ℓ hℓ
  exact plane_morphism_dichotomy hL hb hh hP hL hf huniform (fun m hm => (huniform m hm).le)

end OMA.S_mo_460505.LobachevskyBound
