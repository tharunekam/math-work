import EmptyArcLift

namespace W91.EmptyArcExtension

theorem marked_pair_unique {G : Type*} [AddCommGroup G] {S : Set G} (hs : IsSidon S)
    {d x y : G} (hd : d ≠ 0) (hx : x ∈ S) (hy : y ∈ S)
    (hxd : x+d ∈ S) (hyd : y+d ∈ S) : x=y := by
  rcases hs x hx y hy (y+d) hyd (x+d) hxd (by abel) with ha | ha
  · exact ha.1
  · have h : x+d=x+0 := by simpa using ha.1.symm
    exact (hd (add_left_cancel h)).elim

def avoids {M : ℕ} (S : Finset (ZMod M)) (L : ℕ) (t : ZMod M) : Prop :=
  ∀ i : ℕ, i<L → t+(i : ZMod M) ∉ S

private theorem blocked_endpoints {M : ℕ} [NeZero M] (S : Finset (ZMod M))
    (L : ℕ) (hnone : ¬ ∃ v : ZMod M, avoids S (L+1) v)
    (w : ZMod M) (hw : avoids S L w) : w-1 ∈ S ∧ w+(L : ZMod M) ∈ S := by
  constructor
  · by_contra h
    apply hnone
    refine ⟨w-1, ?_⟩
    intro i hi
    cases i with
    | zero => simpa using h
    | succ j =>
      have he : w-1+((j+1 : ℕ) : ZMod M) = w+(j : ZMod M) := by push_cast; abel
      rw [he]
      exact hw j (by omega)
  · by_contra h
    apply hnone
    refine ⟨w, ?_⟩
    intro i hi
    by_cases hi' : i<L
    · exact hw i hi'
    · have he : i=L := by omega
      simpa only [he] using h


/-- Two different starting phases with L empty sites force an arc one site longer. -/
theorem two_phases_extend {M : ℕ} [NeZero M] (S : Finset (ZMod M))
    (hs : IsSidon (S : Set (ZMod M))) (L : ℕ) (hL : L+1 < M)
    {t u : ZMod M} (htu : t ≠ u) (ht : avoids S L t) (hu : avoids S L u) :
    ∃ v : ZMod M, avoids S (L+1) v := by
  classical
  by_contra hnone
  have hd : ((L+1 : ℕ) : ZMod M) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hL, ZMod.val_zero] at hval
    omega
  have eqend (w : ZMod M) : w-1+((L+1 : ℕ) : ZMod M) = w+(L : ZMod M) := by
    push_cast
    abel
  obtain ⟨ht₀,ht₁⟩ := blocked_endpoints S L hnone t ht
  obtain ⟨hu₀,hu₁⟩ := blocked_endpoints S L hnone u hu
  have he : t-1=u-1 := marked_pair_unique hs hd ht₀ hu₀
    ((eqend t).symm ▸ ht₁) ((eqend u).symm ▸ hu₁)
  exact htu (by simpa using congrArg (fun z : ZMod M => z+1) he)

/-- An interior mark between the unique marked pair at separation L+1
prevents an empty L-window from being maximal. -/
theorem extend_of_interior_mark {M : ℕ} [NeZero M] (S : Finset (ZMod M))
    (hs : IsSidon (S : Set (ZMod M))) (L j : ℕ) (hL : L+1 < M)
    (hj : 0 < j) (hjL : j ≤ L) (a t : ZMod M)
    (ha : a ∈ S) (haend : a+((L+1 : ℕ) : ZMod M) ∈ S)
    (hmid : a+(j : ZMod M) ∈ S) (ht : avoids S L t) :
    ∃ v : ZMod M, avoids S (L+1) v := by
  classical
  by_contra hnone
  obtain ⟨hl,hr⟩ := blocked_endpoints S L hnone t ht
  have hd : ((L+1 : ℕ) : ZMod M) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hL, ZMod.val_zero] at hv
    omega
  have he : t-1+((L+1 : ℕ) : ZMod M) = t+(L : ZMod M) := by push_cast; abel
  have hstart : a=t-1 := marked_pair_unique hs hd ha hl haend (he.symm ▸ hr)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  apply ht k (by omega)
  have he' : a+((k+1 : ℕ) : ZMod M) = t+(k : ZMod M) := by rw [hstart]; push_cast; abel
  exact he' ▸ hmid

/-- One quartic identity describes both successive collinearity tests, over
every characteristic. The variables are a generator and its conjugate. -/
theorem conjugate_secant_identity {F : Type*} [CommRing F] (x y : F) :
    (y^2-1)*(x*y^2-1) - (x^2-1)*(y*x^2-1) =
      (y-x)*((x*y)*(x+y)^2-(x*y)^2-x*y-(x+y)) := by ring

/-- A base-field multiple of the secant joining two trace-one points lies
on the same affine level set. -/
theorem affine_secant_preserves_hit {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E →ₗ[F] F) (z A B : E) (c : F)
    (hc : B-1 = algebraMap F E c * (A-1)) (h₀ : f z=1) (hA : f (z*A)=1) :
    f (z*B)=1 := by
  have hB : B = 1 + algebraMap F E c * (A-1) := by linear_combination hc
  have hv : z*B = z+c • (z*A-z) := by rw [hB, Algebra.smul_def]; ring
  rw [hv, map_add, map_smul, map_sub, hA, h₀, sub_self, smul_zero, add_zero]

/-- A quadratic Frobenius determinant detects when the secant ratio
is fixed by the conjugation automorphism. -/
theorem secant_ratio_fixed {E : Type*} [Field E] (σ : E ≃+* E) (A B : E)
    (hA : A ≠ 1) (hdet : (B-1)*(σ A-1)=(σ B-1)*(A-1)) :
    σ ((B-1)/(A-1)) = (B-1)/(A-1) := by
  have ha : A-1 ≠ 0 := sub_ne_zero.mpr hA
  have hs : σ A-1 ≠ 0 := by
    rw [← map_one σ, ← map_sub]
    exact (map_ne_zero σ).mpr ha
  rw [map_div₀, map_sub, map_sub, map_one, div_eq_div_iff hs ha]
  exact hdet.symm


/-- A missing cyclic difference rules out maximality of an empty arc. -/
theorem extend_of_missing_difference {M : ℕ} [NeZero M] (S : Finset (ZMod M)) (L : ℕ)
    (hmiss : ∀ w ∈ S, w+((L+1 : ℕ) : ZMod M) ∉ S)
    {t : ZMod M} (ht : avoids S L t) : ∃ v, avoids S (L+1) v := by
  classical
  by_contra hnone
  obtain ⟨hl,hr⟩ := blocked_endpoints S L hnone t ht
  apply hmiss (t-1) hl
  have he : t-1+((L+1 : ℕ) : ZMod M) = t+(L : ZMod M) := by push_cast; abel
  exact he.symm ▸ hr

/-- Two occupied triples and one missing subgroup difference transfer the
shorter field construction to the 2q+2-site arc. -/
theorem three_successive_extensions {M : ℕ} [NeZero M] (S : Finset (ZMod M))
    (hs : IsSidon (S : Set (ZMod M))) (q : ℕ) (hq : 3 ≤ q) (hm : 2*q+2 < M)
    (first : ∃ a ∈ S, a+((2*q : ℕ) : ZMod M) ∈ S ∧ a+((q+2 : ℕ) : ZMod M) ∈ S)
    (second : ∃ a ∈ S, a+((2*q+1 : ℕ) : ZMod M) ∈ S ∧ a+(2 : ZMod M) ∈ S)
    (missing : ∀ a ∈ S, a+((2*q+2 : ℕ) : ZMod M) ∉ S)
    (start : ∃ t, avoids S (2*q-1) t) : ∃ v, avoids S (2*q+2) v := by
  obtain ⟨t,ht⟩ := start
  obtain ⟨a,ha,he,hi⟩ := first
  have hn : 2*q-1+1 = 2*q := by omega
  have h₁ := extend_of_interior_mark S hs (2*q-1) (q+2) (by omega) (by omega)
    (by omega) a t ha (by rwa [hn]) hi ht
  rw [hn] at h₁
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨b,hb,he',hi'⟩ := second
  obtain ⟨v,hv⟩ := extend_of_interior_mark S hs (2*q) 2 (by omega) (by omega)
    (by omega) b u hb he' (by simpa only [Nat.cast_ofNat] using hi') hu
  exact extend_of_missing_difference S (2*q+1) missing hv

/-- An affine level equal to one cannot contain a pair differing by a
nonidentity base-field scaling. -/
theorem base_scale_cannot_hit_twice {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E →ₗ[F] F) (z : E) {c : F} (hc : c ≠ 1) (hz : f z=1) :
    f (c • z) ≠ 1 := by
  simpa only [map_smul, hz, smul_eq_mul, mul_one] using hc


end W91.EmptyArcExtension
