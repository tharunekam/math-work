import E39HeightClassSelection

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- The 2m residues modulo 2m include exactly m possible odd residues. -/
def oddIndex (m p : ℕ) : ℕ := (p%(2*m))/2

theorem odd_index_spec {m p : ℕ} (hm : 0<m) (odd : p%2=1) :
    oddIndex m p<m ∧ p%(2*m)=2*oddIndex m p+1 := by
  have small := Nat.mod_lt p (show 0<2*m by omega)
  have same := Nat.mod_mod_of_dvd p (show 2∣2*m from ⟨m,rfl⟩)
  unfold oddIndex
  omega

theorem heavy_odd_residue (S : Finset ℕ) (m : ℕ) (hm : 0<m)
    (odd : ∀ p∈S,p%2=1) : ∃ t<m, S.card≤m*(S.filter fun p => oddIndex m p=t).card ∧
      ∀ p∈S, oddIndex m p=t → p%(2*m)=2*t+1 := by
  obtain ⟨t,ht,ct⟩ := heavy_class S (oddIndex m) m hm
    (fun p hp => (odd_index_spec hm (odd p hp)).1)
  exact ⟨t,ht,ct, fun p hp eq => by simpa only [eq] using (odd_index_spec hm (odd p hp)).2⟩

/-- The chosen high residue and the chosen low residue may differ. Equal
residues separately at each of the two heights suffice for both products. -/
theorem selected_moduli (lo hi : List ℕ) {a b c d M : ℕ}
    (ac : a%M=c%M) (bd : b%M=d%M)
    (low : ∀ q∈lo, (a*b)%q=(c*d)%q) (high : ∀ q∈hi, c%q=a%q) :
    (∀ q∈M::lo, (a*b)%q=(c*d)%q) ∧ (∀ q∈M::hi,c%q=a%q) := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with eq|mem
    · rw [eq,Nat.mul_mod a b M,Nat.mul_mod c d M,ac,bd]
    · exact low q mem
  · intro q hq
    rcases List.mem_cons.mp hq with eq|mem
    · simpa only [eq] using ac.symm
    · exact high q mem

/-- Every original physical collision still supplies its two reconstructed
labels when both entire residue blocks are multiplied by M. -/
theorem residue_owners_complete (lo hi : List ℕ) (cl : coprimeChain lo) (ch : coprimeChain hi)
    {large : Finset ℕ} {small : List ℕ} {a b c d A B M : ℕ}
    (ml : Nat.Coprime M lo.prod) (mh : Nat.Coprime M hi.prod)
    (aa : a∈large) (dd : d∈small) (az : a≠0) (bd : b≠d) (ac : a≠c) (pr : a*b≠c*d)
    (low : ∀ q∈lo, (a*b)%q=(c*d)%q) (high : ∀ q∈hi,c%q=a%q)
    (resHigh : a%M=c%M) (resLow : b%M=d%M)
    (lp : 0<M*lo.prod) (hp : 0<M*hi.prod)
    (smallTop : max (a*b) (c*d)≤A*B) (largeTop : max c a≤A)
    {test : ℕ → ℕ → ℤ → ℤ → Prop} (pass : test a d b c) :
    a∈owners large small (M*lo.prod) (M*hi.prod) (A*B/(M*lo.prod)) (A/(M*hi.prod)) test := by
  classical
  obtain ⟨lmod,hmod⟩ := selected_moduli lo hi resHigh resLow low high
  obtain ⟨u,hu,ub⟩ := signed_residue_gap (M::lo) ⟨ml,cl⟩ lmod
  obtain ⟨v,hv,vb⟩ := signed_residue_gap (M::hi) ⟨mh,ch⟩ hmod
  have lowEq : (a:ℤ)*b-(c:ℤ)*d=((M*lo.prod:ℕ):ℤ)*u := by
    simpa only [List.prod_cons,Int.natCast_mul] using hu
  have highEq : (c:ℤ)-a=((M*hi.prod:ℕ):ℤ)*v := hv
  have u0 : u≠0 := by
    intro e
    rw [e,mul_zero] at lowEq
    have h := sub_eq_zero.mp lowEq
    exact pr (by exact_mod_cast h)
  have v0 : v≠0 := by
    intro e
    rw [e,mul_zero] at highEq
    exact ac (by exact_mod_cast (sub_eq_zero.mp highEq).symm)
  have lu : u.natAbs≤A*B/(M*lo.prod) :=
    (Nat.le_div_iff_mul_le lp).mpr (by rw [Nat.mul_comm]; exact ub.trans smallTop)
  have lv : v.natAbs≤A/(M*hi.prod) :=
    (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact vb.trans largeTop)
  obtain ⟨z,hz,t,ht,nz,div,pair⟩ := record_of_gaps (by exact_mod_cast az : (a:ℤ)≠0)
    (by exact_mod_cast bd : (b:ℤ)≠d) u0 v0 lu lv lowEq highEq
  exact Finset.mem_filter.mpr ⟨aa,z,hz,t,ht,d,dd,nz,div,((b:ℤ),(c:ℤ)),pair,pass⟩

/-- Filtering to one odd class costs at most m in the cohort size while the
oriented record count gains a factor m squared against the full prime budget. -/
theorem residue_prime_charge (m q r A B bits : ℕ) :
    (OddPrimeWitness.oriented (2*m*q) (2*m*r) (A*B/(2*m*q)) (A/(2*m*r))
      (PrimeWindow.labels bits B)).length*(q*r)*bits*(m*m)≤(A*A)*(B*B) := by
  let small := PrimeWindow.labels bits B
  have first := Nat.div_mul_le_self (A*B) (2*m*q)
  have second := Nat.div_mul_le_self A (2*m*r)
  have scaled := Nat.mul_le_mul (Nat.mul_le_mul first second) (PrimeWindow.label_charge bits B)
  rw [OddPrimeWitness.length]
  change (2*(A*B/(2*m*q)))*((A/(2*m*r))*small.length)*(q*r)*bits*(m*m)≤(A*A)*(B*B)
  have doubled : 2*((2*(A*B/(2*m*q)))*((A/(2*m*r))*small.length)*(q*r)*bits*(m*m))≤
      2*((A*A)*(B*B)) := calc
    _ = ((A*B/(2*m*q)*(2*m*q))*(A/(2*m*r)*(2*m*r)))*(bits*small.length) := by ring
    _ ≤ ((A*B)*A)*(2*B) := scaled
    _ = _ := by ring
  omega

theorem residue_low_overlap (lo : List ℕ) (cl : coprimeChain lo) {a b c d q M A B : ℕ}
    (ml : Nat.Coprime M lo.prod) (hprod : lo.prod=q) (pr : a*b≠c*d)
    (ac : a%M=c%M) (bd : b%M=d%M) (low : ∀ n∈lo,(a*b)%n=(c*d)%n)
    (top : max (a*b) (c*d)≤A*B) : M*q≤A*B := by
  obtain ⟨all,_⟩ := selected_moduli lo [] ac bd low (by simp)
  have h := (residue_product_bound (M::lo) ⟨ml,cl⟩ all pr).trans top
  simpa only [List.prod_cons,hprod] using h

/-- Selecting one of 2^j odd residue classes excludes the first j shells
of A*B=2^(Y+Q+1). Already j=1 excludes the unit shell at half density. -/
theorem residue_shell_index {j Y Q q : ℕ} (strict : 2^Y<q)
    (fits : 2^(j+1)*q≤2^(Y+Q+1)) : j<Q := by
  by_contra! wrong
  have pow : (2:ℕ)^(Y+Q+1)≤2^(Y+j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have fact : (2:ℕ)^(Y+j+1)=2^(j+1)*2^Y := by rw [show Y+j+1=j+1+Y by omega,Nat.pow_add]
  have lt := Nat.mul_lt_mul_of_pos_left strict (by positivity : 0<2^(j+1))
  omega

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.odd_index_spec
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.heavy_odd_residue
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.selected_moduli
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.residue_owners_complete
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.residue_prime_charge
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.residue_low_overlap
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.residue_shell_index
