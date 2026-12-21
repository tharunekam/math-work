import E39PrimeWitnesses
import CompleteDeletionBound

namespace DenseSidon.MixedRadix.OddPrimeWitness

/-- Only positive upper-block quotients are needed after simultaneous change of sign. -/
def oriented (q r U V : ℕ) (small : List ℕ) : List ℤ :=
  (signedCoefficients U).flatMap fun u => (oneThrough V).flatMap fun v : ℕ =>
    small.map fun d : ℕ => (q : ℤ)*u+(r : ℤ)*(v : ℤ)*(d : ℤ)

private theorem uniform {α β : Type} (xs : List α) (f : α → List β) (n : ℕ)
    (size : ∀ x, (f x).length=n) : (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,size,ih,List.length_cons,Nat.succ_mul]
    omega

theorem length (q r U V : ℕ) (small : List ℕ) :
    (oriented q r U V small).length = (2*U)*(V*small.length) := by
  unfold oriented
  rw [uniform _ _ (V*small.length) (fun u => by
    rw [uniform _ _ small.length (fun v => List.length_map _),oneThrough_length]),
    signedCoefficients_length]

theorem member_signed {q r U V : ℕ} {small : List ℕ} {w : ℤ}
    (h : w ∈ oriented q r U V small) : w ∈ collisionList q r U V small := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  have pair := oneThrough_mem.mp hv
  exact List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨(v:ℤ),
    signedCoefficients_mem (by exact_mod_cast (Nat.ne_of_gt pair.1)) (by simpa using pair.2),
    List.mem_map.mpr ⟨d,hd,rfl⟩⟩⟩

private theorem normalize {q r U V d : ℕ} {small : List ℕ} {u v : ℤ}
    (un : u≠0) (vn : v≠0) (hu : u.natAbs ≤ U) (hv : v.natAbs ≤ V) (hd : d∈small) :
    ∃ t ∈ oriented q r U V small,
      t=(q:ℤ)*u+(r:ℤ)*v*d ∨ t=-((q:ℤ)*u+(r:ℤ)*v*d) := by
  cases v with
  | ofNat n =>
    have hn : 0<n := Nat.pos_of_ne_zero fun e => vn (by subst e; rfl)
    refine ⟨_,List.mem_flatMap.mpr ⟨u,signedCoefficients_mem un hu,List.mem_flatMap.mpr
      ⟨n,oneThrough_mem.mpr ⟨hn,hv⟩,List.mem_map.mpr ⟨d,hd,rfl⟩⟩⟩,Or.inl rfl⟩
  | negSucc n =>
    have negbound : (-u).natAbs ≤ U := by simpa using hu
    refine ⟨_,List.mem_flatMap.mpr ⟨-u,signedCoefficients_mem (neg_ne_zero.mpr un) negbound,
      List.mem_flatMap.mpr ⟨n+1,oneThrough_mem.mpr ⟨by omega,hv⟩,
        List.mem_map.mpr ⟨d,hd,rfl⟩⟩⟩,Or.inr ?_⟩
    have opposite : (Int.negSucc n : ℤ) = -((n+1:ℕ):ℤ) := by rfl
    rw [opposite]
    push_cast
    ring

/-- Both residue lists can be augmented by modulus two for odd prime labels and
odd coordinate moduli. The sign choice then leaves one eighth of the original
unrounded coefficient box. Every actual large divisor is retained. -/
theorem covers (lo hi : List ℕ) (cl : coprimeChain lo) (ch : coprimeChain hi)
    (ol : Nat.Coprime 2 lo.prod) (oh : Nat.Coprime 2 hi.prod)
    {a b c d A B : ℕ} (ap : 0<a) (bd : b≠d) (ac : a≠c) (pr : a*b≠c*d)
    (low : ∀ q, q∈lo → (a*b)%q=(c*d)%q) (high : ∀ q, q∈hi → c%q=a%q)
    (pLow : (a*b)%2=(c*d)%2) (pHigh : c%2=a%2)
    (lp : 0<lo.prod) (hp : 0<hi.prod)
    (lcap : max (a*b) (c*d) ≤ A*B) (hcap : max c a ≤ A)
    (small : List ℕ) (hd : d∈small) :
    ∃ w ∈ oriented (2*lo.prod) (2*hi.prod) (A*B/(2*lo.prod)) (A/(2*hi.prod)) small,
      w≠0 ∧ (a:ℤ)∣w := by
  have lmod (q : ℕ) (hq : q∈2::lo) : (a*b)%q=(c*d)%q := by
    rcases List.mem_cons.mp hq with rfl | h
    · exact pLow
    · exact low q h
  have hmod (q : ℕ) (hq : q∈2::hi) : c%q=a%q := by
    rcases List.mem_cons.mp hq with rfl | h
    · exact pHigh
    · exact high q h
  obtain ⟨u,v,un,vn,ub,vb,nz,div⟩ :=
    collision_divisor (2::lo) (2::hi) ⟨ol,cl⟩ ⟨oh,ch⟩ ap bd ac pr lmod hmod
  have lu : u.natAbs ≤ A*B/(2*lo.prod) :=
    (Nat.le_div_iff_mul_le (by omega : 0<2*lo.prod)).mpr (by
      rw [Nat.mul_comm]; exact ub.trans lcap)
  have hv : v.natAbs ≤ A/(2*hi.prod) :=
    (Nat.le_div_iff_mul_le (by omega : 0<2*hi.prod)).mpr (by
      rw [Nat.mul_comm]; exact vb.trans hcap)
  obtain ⟨w,mem,h|h⟩ := normalize (q:=2*lo.prod) (r:=2*hi.prod) un vn lu hv hd
  · subst w
    exact ⟨_,mem,nz,div⟩
  · subst w
    exact ⟨_,mem,neg_ne_zero.mpr nz,dvd_neg.mpr div⟩

/-- The doubled low modulus must also fit in the product of the label caps. -/
theorem low_overlap (lo : List ℕ) (cl : coprimeChain lo) (ol : Nat.Coprime 2 lo.prod)
    {a b c d A B : ℕ} (pr : a*b ≠ c*d) (pLow : (a*b)%2=(c*d)%2)
    (low : ∀ q, q∈lo → (a*b)%q=(c*d)%q) (lcap : max (a*b) (c*d) ≤ A*B) :
    2*lo.prod ≤ A*B := by
  apply (residue_product_bound (2::lo) ⟨ol,cl⟩ _ pr).trans lcap
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact pLow
  · exact low q h

/-- Original prime-window cost, with the eighth gained from two parity
conditions and simultaneous sign symmetry. All factors are integer bounds. -/
theorem prime_charge (q r A B bits : ℕ) :
    (oriented (2*q) (2*r) (A*B/(2*q)) (A/(2*r)) (PrimeWindow.labels bits B)).length *
      (q*r)*bits ≤ (A*A)*(B*B) := by
  let small := PrimeWindow.labels bits B
  have first := Nat.div_mul_le_self (A*B) (2*q)
  have second := Nat.div_mul_le_self A (2*r)
  have scaled := Nat.mul_le_mul (Nat.mul_le_mul first second) (PrimeWindow.label_charge bits B)
  rw [length]
  change (2*(A*B/(2*q)))*((A/(2*r))*small.length)*(q*r)*bits ≤ (A*A)*(B*B)
  have doubled : 2*((2*(A*B/(2*q)))*((A/(2*r))*small.length)*(q*r)*bits) ≤
      2*((A*A)*(B*B)) := calc
    _ = ((A*B/(2*q)*(2*q))*(A/(2*r)*(2*r)))*(bits*small.length) := by ring
    _ ≤ ((A*B)*A)*(2*B) := scaled
    _ = _ := by ring
  omega

end DenseSidon.MixedRadix.OddPrimeWitness
#print axioms DenseSidon.MixedRadix.OddPrimeWitness.member_signed
#print axioms DenseSidon.MixedRadix.OddPrimeWitness.covers
#print axioms DenseSidon.MixedRadix.OddPrimeWitness.low_overlap
#print axioms DenseSidon.MixedRadix.OddPrimeWitness.prime_charge
