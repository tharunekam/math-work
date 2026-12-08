import Mathlib.Tactic
import MixedRadixSidon

/-! Recover unordered pairs of block lengths using three binary columns at each
power of two. Pair addition takes place independently in each radix-four column. -/

namespace DenseSidon.MixedRadix.HeightTags

def bit (x : ℕ) : ℕ → ℕ
  | 0 => x % 2
  | t+1 => bit (x/2) t

theorem bit_lt (x t : ℕ) : bit x t < 2 := by
  induction t generalizing x with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ t ih => exact ih (x/2)

theorem bit_eq_zero {x t : ℕ} (h : x < 2^t) : bit x t = 0 := by
  induction t generalizing x with
  | zero => simp at h; simp [h,bit]
  | succ t ih =>
    change bit (x/2) t = 0
    apply ih
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<2)]
    simpa [Nat.pow_succ] using h

def tag (h t : ℕ) : ℕ :=
  bit h t + 4*bit (h*h) (2*t) + 16*bit (h*h) (2*t+1)

theorem tag_small (h t : ℕ) : tag h t ≤ 21 := by
  have a := bit_lt h t
  have b := bit_lt (h*h) (2*t)
  have c := bit_lt (h*h) (2*t+1)
  unfold tag; omega

theorem tag_expired {h t : ℕ} (hh : h<2^t) : tag h t=0 := by
  have sq : h*h < 2^(2*t) := by
    rw [two_mul,Nat.pow_add]
    exact (Nat.mul_le_mul_left h hh.le).trans_lt (Nat.mul_lt_mul_of_pos_right hh (by positivity))
  have sq' : h*h < 2^(2*t+1) := sq.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  simp [tag,bit_eq_zero hh,bit_eq_zero sq,bit_eq_zero sq']

theorem tag_columns {a b c d t : ℕ} (h : tag a t+tag b t=tag c t+tag d t) :
    bit a t+bit b t=bit c t+bit d t ∧
    bit (a*a) (2*t)+bit (b*b) (2*t)=bit (c*c) (2*t)+bit (d*d) (2*t) ∧
    bit (a*a) (2*t+1)+bit (b*b) (2*t+1)=bit (c*c) (2*t+1)+bit (d*d) (2*t+1) := by
  have h₁ := bit_lt a t
  have h₂ := bit_lt b t
  have h₃ := bit_lt c t
  have h₄ := bit_lt d t
  have h₅ := bit_lt (a*a) (2*t)
  have h₆ := bit_lt (b*b) (2*t)
  have h₇ := bit_lt (c*c) (2*t)
  have h₈ := bit_lt (d*d) (2*t)
  unfold tag at h
  omega

private theorem sum_of_columns (n a b c d : ℕ)
    (ha : a<2^n) (hb : b<2^n) (hc : c<2^n) (hd : d<2^n)
    (same : ∀ t, t<n → bit a t+bit b t=bit c t+bit d t) : a+b=c+d := by
  induction n generalizing a b c d with
  | zero => simp at ha hb hc hd; omega
  | succ n ih =>
    have half (z : ℕ) (hz : z<2^(n+1)) : z/2<2^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<2)]
      simpa [Nat.pow_succ] using hz
    have high := ih (a/2) (b/2) (c/2) (d/2) (half _ ha) (half _ hb) (half _ hc) (half _ hd)
      (fun t ht => same (t+1) (by omega))
    have low := same 0 (by omega)
    change a%2+b%2=c%2+d%2 at low
    omega

/-- The integer sum and quadratic moment determine an unordered pair. -/
theorem unordered_of_moments {a b c d : ℕ} (hs : a+b=c+d)
    (hq : a*a+b*b=c*c+d*d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have p : (a:ℤ)+(b:ℤ)=(c:ℤ)+(d:ℤ) := by exact_mod_cast hs
  have q : (a:ℤ)*a+(b:ℤ)*b=(c:ℤ)*c+(d:ℤ)*d := by exact_mod_cast hq
  have e : ((a:ℤ)-c)*((a:ℤ)-d)=0 := by
    have replace : (b:ℤ)=c+d-a := by omega
    rw [replace] at q
    nlinarith only [q]
  rcases mul_eq_zero.mp e with h|h
  · left; constructor <;> omega
  · right; constructor <;> omega

/-- A pair has the same tag sums at all dyadic marker slots exactly when its
two heights agree up to permutation. -/
theorem unordered_of_tags {a b c d : ℕ} (same : ∀ t, tag a t+tag b t=tag c t+tag d t) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  let n := a*a+b*b+c*c+d*d+a+b+c+d+1
  have grow (m : ℕ) : m<2^m := by
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; have pos : 0 < (2:ℕ)^m := by positivity; omega
  have big := grow n
  have col := fun t => tag_columns (same t)
  apply unordered_of_moments
  · apply sum_of_columns n <;> first | (dsimp [n] at *; omega) | exact fun t _ => (col t).1
  · apply sum_of_columns n <;> try (dsimp [n] at *; omega)
    intro t _
    by_cases e : t%2=0
    · simpa [show 2*(t/2)=t by omega] using (col (t/2)).2.1
    · simpa [show 2*(t/2)+1=t by omega] using (col (t/2)).2.2

def marker (j : ℕ) : Prop := 2^(j+1).log2=j+1
instance (j : ℕ) : Decidable (marker j) := inferInstanceAs (Decidable (2^(j+1).log2=j+1))
def slot (h j : ℕ) : ℕ := if marker j then tag h (j+1).log2 else 0
def radix (q j : ℕ) : ℕ := 2*q*(if marker j then 64 else 1)
def digit (q u h j : ℕ) : ℕ := u + 2*q*slot h j

theorem packed_pair_lt {q u v : ℕ} (hu : u<q) (hv : v<q) (a b j : ℕ) :
    digit q u a j+digit q v b j<radix q j := by
  by_cases m : marker j
  · have t : slot a j+slot b j+1≤64 := by
      simp only [slot,if_pos m]
      have x := tag_small a (j+1).log2
      have y := tag_small b (j+1).log2
      omega
    have z := Nat.mul_le_mul_left (2*q) t
    simp only [digit,radix,if_pos m,Nat.mul_add,Nat.mul_one] at *
    omega
  · simp [digit,slot,radix,m] <;> omega

theorem decode_pair {q u v w x a b c d j : ℕ} (hu : u<q) (hv : v<q)
    (hw : w<q) (hx : x<q) (eq : digit q u a j+digit q v b j=digit q w c j+digit q x d j) :
    u+v=w+x ∧ slot a j+slot b j=slot c j+slot d j := by
  let k:=slot a j+slot b j
  let l:=slot c j+slot d j
  have e : (u+v)+(2*q)*k=(w+x)+(2*q)*l := by simpa [digit,k,l,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq
  have key : k=l := by
    by_cases kl : k<l
    · have inc := Nat.mul_le_mul_left (2*q) (show k+1≤l by omega)
      rw [Nat.mul_succ] at inc; omega
    · by_cases lk : l<k
      · have inc := Nat.mul_le_mul_left (2*q) (show l+1≤k by omega)
        rw [Nat.mul_succ] at inc; omega
      · omega
  rw [key] at e
  exact ⟨by omega,key⟩

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.unordered_of_tags
#print axioms DenseSidon.MixedRadix.HeightTags.decode_pair
