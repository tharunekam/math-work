import E39PrimeReconstruction

namespace DenseSidon.MixedRadix.PrimeReconstruction

private theorem valid_record {q r u v a d e b c : ℤ} (az : a≠0) (bd : b≠d)
    (orientation : e=1 ∨ e = -1) (h : fits q r u v a d e b c) :
    witness q r u v d≠0 ∧ a∣witness q r u v d ∧ (b,c)∈completions q r u v a d := by
  have id : a*(b-d)=e*witness q r u v d := by
    obtain ⟨low,high⟩ := h
    unfold witness
    linear_combination low+d*high
  have nz := mul_ne_zero az (sub_ne_zero.mpr bd)
  rcases orientation with rfl | rfl
  · have eq : witness q r u v d=a*(b-d) := by simpa only [one_mul] using id.symm
    have dw : a∣witness q r u v d := ⟨b-d,eq⟩
    exact ⟨by rw [eq];exact nz,dw,(mem_completions az dw).mpr (Or.inl h)⟩
  · have eq : witness q r u v d=a*(-(b-d)) := by linear_combination id
    have dw : a∣witness q r u v d := ⟨-(b-d),eq⟩
    exact ⟨by rw [eq];exact mul_ne_zero az (neg_ne_zero.mpr (sub_ne_zero.mpr bd)),
      dw,(mem_completions az dw).mpr (Or.inr h)⟩

/-- The actual signed gap equations supply a canonical bounded record retaining
both original labels after orientation normalization. -/
theorem record_of_gaps {q r a b c d u v : ℤ} {U V : ℕ} (az : a≠0) (bd : b≠d)
    (un : u≠0) (vn : v≠0) (ub : u.natAbs≤U) (vb : v.natAbs≤V)
    (low : a*b-c*d=q*u) (high : c-a=r*v) :
    ∃ z ∈ signedCoefficients U, ∃ t ∈ oneThrough V,
      witness q r z t d≠0 ∧ a∣witness q r z t d ∧ (b,c)∈completions q r z t a d := by
  cases v with
  | ofNat n =>
    have np : 0<n := by by_contra! hn; have : n=0 := by omega; subst n; exact vn rfl
    refine ⟨u,signedCoefficients_mem un ub,n,oneThrough_mem.mpr ⟨np,vb⟩,
      valid_record az bd (Or.inl rfl) ?_⟩
    exact ⟨by simpa only [one_mul] using low,by simpa only [one_mul] using high⟩
  | negSucc n =>
    refine ⟨-u,signedCoefficients_mem (neg_ne_zero.mpr un) (by simpa using ub),
      n+1,oneThrough_mem.mpr ⟨by omega,vb⟩,valid_record az bd (Or.inr rfl) ?_⟩
    constructor
    · calc
        _ = q*u := low
        _ = _ := by ring
    · calc
        _ = r*(Int.negSucc n) := high
        _ = _ := by change r*(-((n+1:ℕ):ℤ))=_; ring

/-- A finite set of distinct candidate owners. A record is counted only if an
entire reconstructed pair passes the specified physical test. -/
noncomputable def owners (large : Finset ℕ) (small : List ℕ) (q r U V : ℕ)
    (test : ℕ → ℕ → ℤ → ℤ → Prop) : Finset ℕ := by
  classical
  exact large.filter fun a =>
    ∃ u ∈ signedCoefficients U, ∃ v ∈ oneThrough V, ∃ d ∈ small,
      witness q r u v d≠0 ∧ (a:ℤ)∣witness q r u v d ∧
      ∃ z ∈ completions q r u v a d, test a d z.1 z.2

theorem count_le (large : Finset ℕ) (small : List ℕ) (q r U V : ℕ)
    (test : ℕ → ℕ → ℤ → ℤ → Prop) : (owners large small q r U V test).card ≤ large.card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Membership supplies an actual tested pair satisfying both quotient equations. -/
theorem owners_sound {large : Finset ℕ} {small : List ℕ} {q r U V a : ℕ}
    {test : ℕ → ℕ → ℤ → ℤ → Prop} (az : a≠0) (mem : a∈owners large small q r U V test) :
    a∈large ∧ ∃ u ∈ signedCoefficients U, ∃ v ∈ oneThrough V, ∃ d ∈ small,
      ∃ b c : ℤ, test a d b c ∧
        (fits q r u v a d 1 b c ∨ fits q r u v a d (-1) b c) := by
  classical
  obtain ⟨ha,u,hu,v,hv,d,hd,_,div,z,hz,pass⟩ := Finset.mem_filter.mp mem
  have real := (admissible_iff (test a d) (by exact_mod_cast az) div).mpr ⟨z,hz,pass⟩
  exact ⟨ha,u,hu,v,hv,d,hd,real⟩

/-- The exact two-completion test can be used everywhere the earlier geometric
list bound applies. Unique large prime divisors inject its owner set into the
original list of recorded divisors. -/
theorem count_le_oriented (large : Finset ℕ) (small : List ℕ) (q r U V floor : ℕ)
    (test : ℕ → ℕ → ℤ → ℤ → Prop)
    (cop : ∀ a b, a∈large → b∈large → a≠b → Nat.Coprime a b)
    (lower : ∀ a∈large, floor≤a)
    (upper : ∀ w∈OddPrimeWitness.oriented q r U V small, w.natAbs<floor*floor) :
    (owners large small q r U V test).card ≤ (OddPrimeWitness.oriented q r U V small).length := by
  classical
  let raw := OddPrimeWitness.oriented q r U V small
  let original := divisorOwners (fun p => p∈large) floor raw
  have subset : owners large small q r U V test ⊆ original.toFinset := by
    intro a h
    obtain ⟨ha,u,hu,v,hv,d,hd,nz,div,_⟩ := Finset.mem_filter.mp h
    have mem : witness q r u v d ∈ raw := List.mem_flatMap.mpr
      ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨d,hd,rfl⟩⟩⟩
    exact List.mem_toFinset.mpr (divisorOwners_mem cop ha (lower a ha) div mem nz (upper _ mem))
  calc
    _ ≤ original.toFinset.card := Finset.card_le_card subset
    _ ≤ original.length := original.toFinset_card_le
    _ = _ := divisorOwners_length _ _ _

/-- Two coprime odd-modulus residue blocks, the parity of all labels, and the
original physical predicate suffice to put any genuine discarded owner in the
deduplicated finite set. No fallback owner is used. -/
theorem owners_complete (lo hi : List ℕ) (cl : coprimeChain lo) (ch : coprimeChain hi)
    (ol : Nat.Coprime 2 lo.prod) (oh : Nat.Coprime 2 hi.prod)
    {large : Finset ℕ} {small : List ℕ} {a b c d A B : ℕ} (aa : a∈large) (dd : d∈small)
    (az : a≠0) (bd : b≠d) (ac : a≠c) (pr : a*b≠c*d)
    (low : ∀ q, q∈lo → (a*b)%q=(c*d)%q) (high : ∀ q, q∈hi → c%q=a%q)
    (parityLow : (a*b)%2=(c*d)%2) (parityHigh : c%2=a%2)
    (lp : 0<lo.prod) (hp : 0<hi.prod)
    (smallTop : max (a*b) (c*d) ≤ A*B) (largeTop : max c a ≤ A)
    {test : ℕ → ℕ → ℤ → ℤ → Prop} (pass : test a d b c) :
    a∈owners large small (2*lo.prod) (2*hi.prod) (A*B/(2*lo.prod)) (A/(2*hi.prod)) test := by
  classical
  have lmod (q : ℕ) (hq : q∈2::lo) : (a*b)%q=(c*d)%q := by
    rcases List.mem_cons.mp hq with rfl | h
    · exact parityLow
    · exact low q h
  have hmod (q : ℕ) (hq : q∈2::hi) : c%q=a%q := by
    rcases List.mem_cons.mp hq with rfl | h
    · exact parityHigh
    · exact high q h
  obtain ⟨u,hu,ub⟩ := signed_residue_gap (2::lo) ⟨ol,cl⟩ lmod
  obtain ⟨v,hv,vb⟩ := signed_residue_gap (2::hi) ⟨oh,ch⟩ hmod
  have lowEq : (a:ℤ)*b-(c:ℤ)*d=((2*lo.prod:ℕ):ℤ)*u := by
    simpa only [List.prod_cons,Int.natCast_mul] using hu
  have highEq : (c:ℤ)-a=((2*hi.prod:ℕ):ℤ)*v := hv
  have u0 : u≠0 := by
    intro hu0
    rw [hu0,mul_zero] at lowEq
    have same : (a:ℤ)*b=(c:ℤ)*d := sub_eq_zero.mp lowEq
    exact pr (by exact_mod_cast same)
  have v0 : v≠0 := by
    intro hv0
    rw [hv0,mul_zero] at highEq
    have same : (c:ℤ)=(a:ℤ) := sub_eq_zero.mp highEq
    exact ac (by exact_mod_cast same.symm)
  have lu : u.natAbs ≤ A*B/(2*lo.prod) :=
    (Nat.le_div_iff_mul_le (by omega : 0<2*lo.prod)).mpr (by rw [Nat.mul_comm]; exact ub.trans smallTop)
  have lv : v.natAbs ≤ A/(2*hi.prod) :=
    (Nat.le_div_iff_mul_le (by omega : 0<2*hi.prod)).mpr (by rw [Nat.mul_comm]; exact vb.trans largeTop)
  obtain ⟨z,hz,t,ht,nz,div,pair⟩ := record_of_gaps (by exact_mod_cast az : (a:ℤ)≠0)
    (by exact_mod_cast bd : (b:ℤ)≠d) u0 v0 lu lv lowEq highEq
  exact Finset.mem_filter.mpr ⟨aa,z,hz,t,ht,d,dd,nz,div,((b:ℤ),(c:ℤ)),pair,pass⟩

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.record_of_gaps
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.count_le
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.owners_sound
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.count_le_oriented
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.owners_complete
