import E39PrunedPrimeOwners
import E39OneDigitWindow

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- Append a bounded discrete-log digit to every original word. -/
def productWord (B : ℕ) (digit word : ℕ → ℕ) (p : ℕ) : ℕ := (2*B)*word p+digit p

theorem product_projection {B M g a b c d : ℕ} (hp : 0<B) (digit word : ℕ → ℕ)
    (ba : digit a<B) (bb : digit b<B) (bc : digit c<B) (bd : digit d<B)
    (ra : a%M=g^(digit a)%M) (rb : b%M=g^(digit b)%M)
    (rc : c%M=g^(digit c)%M) (rd : d%M=g^(digit d)%M)
    (eq : productWord B digit word a+productWord B digit word b=
      productWord B digit word c+productWord B digit word d) :
    word a+word b=word c+word d ∧ (a*b)%M=(c*d)%M := by
  have form (x y : ℕ) : productWord B digit word x+productWord B digit word y=
      (2*B)*(word x+word y)+(digit x+digit y) := by unfold productWord; ring
  rw [form a b,form c d] at eq
  have digits := congrArg (fun z => z%(2*B)) eq
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : digit a+digit b<2*B),
    Nat.mod_eq_of_lt (by omega : digit c+digit d<2*B)] at digits
  have old := Nat.eq_of_mul_eq_mul_left (by omega : 0<2*B)
    (show (2*B)*(word a+word b)=(2*B)*(word c+word d) by omega)
  exact ⟨old,residue_of_digit_sum ra rb rc rd digits⟩

/-- Every reconstructed large owner still passes the original two-completion
test when the extra coprime modulus is required only for the low product. -/
theorem product_tag_owner (lo hi : List ℕ) (cl : coprimeChain lo) (ch : coprimeChain hi)
    {M A B a b c d : ℕ} (ml : Nat.Coprime M lo.prod) (oddM : Nat.Coprime 2 M)
    (oddLo : Nat.Coprime 2 lo.prod) (oddHi : Nat.Coprime 2 hi.prod)
    {large : Finset ℕ} {small : List ℕ} (aa : a∈large) (dd : d∈small)
    (az : a≠0) (bd : b≠d) (ac : a≠c) (pr : a*b≠c*d)
    (low : ∀ q∈lo,(a*b)%q=(c*d)%q) (high : ∀ q∈hi,c%q=a%q)
    (extra : (a*b)%M=(c*d)%M) (pl : (a*b)%2=(c*d)%2) (ph : c%2=a%2)
    (pos : 0<M) (lp : 0<lo.prod) (hp : 0<hi.prod)
    (sc : max (a*b) (c*d)≤A*B) (hc : max c a≤A)
    {test : ℕ → ℕ → ℤ → ℤ → Prop} (pass : test a d b c) :
    a∈owners large small (2*(M*lo.prod)) (2*hi.prod) (A*B/(2*(M*lo.prod))) (A/(2*hi.prod)) test := by
  apply owners_complete (M::lo) hi ⟨ml,cl⟩ ch (oddM.mul_right oddLo) oddHi aa dd az bd ac pr
    _ high pl ph (Nat.mul_pos pos lp) hp sc hc pass
  intro q hq
  rcases List.mem_cons.mp hq with e|e
  · simpa [e] using extra
  · exact low q e

/-- The low quotient alone gains the factor M, with every low prime label
included. This keeps the entire small-label prime budget in the estimate. -/
theorem single_prime_charge (M q r A B bits : ℕ) :
    (OddPrimeWitness.oriented (2*M*q) (2*r) (A*B/(2*M*q)) (A/(2*r))
      (PrimeWindow.labels bits B)).length*(q*r)*bits*M≤(A*A)*(B*B) := by
  let small:=PrimeWindow.labels bits B
  have first:=Nat.div_mul_le_self (A*B) (2*M*q)
  have second:=Nat.div_mul_le_self A (2*r)
  have scaled:=Nat.mul_le_mul (Nat.mul_le_mul first second) (PrimeWindow.label_charge bits B)
  rw [OddPrimeWitness.length]
  change (2*(A*B/(2*M*q)))*((A/(2*r))*small.length)*(q*r)*bits*M≤(A*A)*(B*B)
  have twice : 2*((2*(A*B/(2*M*q)))*((A/(2*r))*small.length)*(q*r)*bits*M)≤
      2*((A*A)*(B*B)) := calc
    _ = ((A*B/(2*M*q)*(2*M*q))*(A/(2*r)*(2*r)))*(bits*small.length) := by ring
    _ ≤ ((A*B)*A)*(2*B) := scaled
    _ = _ := by ring
  omega

/-- Even after translation, two ordered distinct original words are separated
by more than B. An unbounded common digit range cannot preserve a fixed dense
prefix merely by translating each finite construction. -/
theorem product_word_spacing {B x y : ℕ} {digit word : ℕ → ℕ}
    (below : digit x<B) (ordered : word x<word y) :
    productWord B digit word x+B<productWord B digit word y := by
  have step := Nat.mul_le_mul_left (2*B) (show word x+1≤word y by omega)
  rw [Nat.mul_add,Nat.mul_one] at step
  unfold productWord
  omega

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.product_projection
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.product_tag_owner
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.single_prime_charge
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.product_word_spacing
