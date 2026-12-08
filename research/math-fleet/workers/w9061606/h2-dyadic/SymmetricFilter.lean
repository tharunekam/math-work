module
public import UniformTail

@[expose] public section
namespace Erdos1191.SymmetricFilter
open Finset

/-- Labels whose true lower endpoints are within one logarithmic factor on
both sides of the square of the actual gap length. -/
def labels (b : ℕ → ℕ) (K G : ℕ) := (Icc 1 G).filter (fun d =>
  d^2≤K*b d*(Nat.log 4 d+1) ∧ b d≤K*d^2*(Nat.log 4 d+1))

private theorem lin (n : ℕ) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- Removing the smallest labels from a G/log G-sized set changes the
logarithmic factor by only a constant. -/
theorem logs {G d a : ℕ} (gp : 0<G) (scale : G<a*(Nat.log 4 G+1)*d) :
    Nat.log 4 G+1 ≤ (a+2)*(Nat.log 4 d+1) := by
  let n := Nat.log 4 G
  let z := Nat.log 4 d+1
  have lower : 4^n≤G := Nat.pow_log_le_self 4 gp.ne'
  have upper : d<4^z := Nat.lt_pow_succ_log_self (by decide) d
  have first : a≤2^a := (Nat.le_succ a).trans (lin a)
  have sep := Nat.mul_le_mul (Nat.mul_le_mul first (lin n)) upper.le
  have threshold : n<a+2*z := by
    by_contra! bad
    have exp : a+n+2*z≤2*n := by omega
    have le := Nat.pow_le_pow_right (n:=2) (by decide) exp
    have pow : (2:ℕ)^(a+n+2*z)=2^a*2^n*4^z := by
      rw [pow_add (2:ℕ) (a+n) (2*z),pow_add (2:ℕ) a n,pow_mul (2:ℕ) 2 z]; rfl
    rw [pow,pow_mul (2:ℕ) 2 n] at le
    change (2:ℕ)^a*2^n*4^z≤4^n at le
    exact (Nat.not_lt_of_ge (sep.trans (le.trans lower))) scale
  have zp : 0<z := Nat.succ_pos _
  have pay := Nat.le_mul_of_pos_right a zp
  change n+1≤(a+2)*z
  nlinarith only [threshold,pay]

/-- A certificate on labels with a common upper cutoff becomes a genuine
two-sided condition in each gap's own size, retaining a G/log G count. -/
theorem transfer (b : ℕ → ℕ) (G A B K : ℕ) (gp : 0<G) (D : Finset ℕ)
    (live : ∀ d∈D, d∈Icc 1 G ∧ d^2≤K*b d*(Nat.log 4 d+1) ∧
       (Nat.log 4 G+1)*b d≤B*G^2)
    (many : G≤A*(Nat.log 4 G+1)*D.card) :
    let C := K+B*(2*A)^2*(2*A+2)
    G≤2*A*(Nat.log 4 G+1)*(labels b C G).card := by
  classical
  intro C
  let z := Nat.log 4 G+1
  let T := 2*A*z
  have ap : 0<A := by
    by_contra! bad
    have eq : A=0 := by omega
    simp [eq] at many
    omega
  have zp : 0<z := Nat.succ_pos _
  have tp : 0<T := Nat.mul_pos (Nat.mul_pos (by decide) ap) zp
  have sub : D⊆Icc 1 (G/T) ∪ labels b C G := by
    intro d hd
    obtain ⟨range,lo,hi⟩ := live d hd
    by_cases low : d≤G/T
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp range).1,low⟩)
    · have big := (Nat.div_lt_iff_lt_mul tp).mp (show G/T<d by omega)
      rw [Nat.mul_comm d] at big
      have similar := logs gp big
      change z≤(2*A+2)*(Nat.log 4 d+1) at similar
      have first : b d≤B*(2*A)^2*z*d^2 := by
        change z*b d≤B*G^2 at hi
        have sq := Nat.mul_le_mul_left B (Nat.pow_le_pow_left big.le 2)
        change B*G^2≤B*(2*A*z*d)^2 at sq
        by_contra! bad
        have excess := Nat.mul_lt_mul_of_pos_left bad zp
        nlinarith only [hi,sq,excess]
      have rest := Nat.mul_le_mul_left (B*(2*A)^2*d^2) similar
      have lcharge := Nat.mul_le_mul_right (b d*(Nat.log 4 d+1)) (show K≤C by dsimp [C]; omega)
      have hcharge := Nat.mul_le_mul_right (d^2*(Nat.log 4 d+1))
        (show B*(2*A)^2*(2*A+2)≤C by dsimp [C]; omega)
      exact mem_union_right _ (mem_filter.mpr ⟨range,by nlinarith only [lo,lcharge],
        by nlinarith only [first,rest,hcharge]⟩)
  have cap := (card_le_card sub).trans (card_union_le ..)
  have total : D.card≤G/T+(labels b C G).card := by simpa using cap
  have scale := Nat.mul_le_mul_left (A*z) total
  have rem := Nat.div_mul_le_self G T
  change G/T*(2*A*z)≤G at rem
  change G≤A*z*D.card at many
  change G≤2*A*z*(labels b C G).card
  nlinarith only [scale,rem,many]

end Erdos1191.SymmetricFilter
#print axioms Erdos1191.SymmetricFilter.logs
#print axioms Erdos1191.SymmetricFilter.transfer
