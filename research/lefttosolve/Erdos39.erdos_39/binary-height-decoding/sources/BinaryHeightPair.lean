import BinaryHeightMaximum
import Init.Data.Nat.Lemmas

/-! Subtract the known larger marker before reading the other marker and every
payload-pair column. No assumption forbids carries in the original word sum. -/
namespace DenseSidon.MixedRadix.BinaryHeight

open HeightTags (marker bit bit_lt)

private theorem prefix_add (r f g : Nat → Nat) (k : Nat) :
    prefixValue r (fun i => f i+g i) k=prefixValue r f k+prefixValue r g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prefixValue,ih,Nat.mul_add]; omega

private theorem prefix_same (r f g : Nat → Nat) (k : Nat) (same : ∀ i, i<k → f i=g i) :
    prefixValue r f k=prefixValue r g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixValue,prefixValue,ih (fun i hi => same i (by omega)),same k (by omega)]

private theorem padding (r d : Nat → Nat) {h n : Nat} (le : h≤n)
    (zero : ∀ j, h≤j → d j=0) : prefixValue r d n=prefixValue r d h := by
  induction n with
  | zero =>
    have e : h=0 := by omega
    subst h
    rfl
  | succ n ih =>
    by_cases e : h=n+1
    · rw [e]
    · have hn : h≤n := by omega
      simp only [prefixValue,zero n hn,Nat.mul_zero,Nat.add_zero]
      exact ih hn

private theorem packed_zero {q u : Nat → Nat} {h j : Nat} (hv : Valid q u h)
    (hj : h≤j) : packed q u h j=0 := by
  simp [packed,hv.2 j hj,top_tag (show h≤j+1 by omega)]

private theorem unique_prefix {r f g : Nat → Nat} (n : Nat)
    (hf : ∀ j, j<n → f j<r j) (hg : ∀ j, j<n → g j<r j)
    (same : prefixValue r f n=prefixValue r g n) : ∀ j, j<n → f j=g j := by
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    have af:=prefix_lt n (fun j hj => hf j (by omega))
    have ag:=prefix_lt n (fun j hj => hg j (by omega))
    change prefixValue r f n+places r n*f n=prefixValue r g n+places r n*g n at same
    have top : f n=g n := by
      by_cases h : f n<g n
      · have d:=Nat.mul_le_mul_left (places r n) (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at d; omega
      · by_cases k : g n<f n
        · have d:=Nat.mul_le_mul_left (places r n) (Nat.succ_le_of_lt k)
          rw [Nat.mul_succ] at d; omega
        · omega
    rw [top] at same
    intro j hj
    by_cases e : j=n
    · exact e ▸ top
    · exact ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) (by omega) j (by omega)

def residual (q u v : Nat → Nat) (b j : Nat) := (u j+v j)+2*q j*tag b j

private theorem split_sum {q u v : Nat → Nat} {a b : Nat}
    (hv : Valid q v b) (ba : b≤a) :
    word q u a+word q v b =
      prefixValue (radix q) (residual q u v b) a+
      prefixValue (radix q) (fun j => 2*q j*tag a j) a := by
  unfold word
  rw [←padding (radix q) (packed q v b) ba (fun _ hj => packed_zero hv hj),
    ←prefix_add,←prefix_add]
  apply prefix_same
  intro j _
  unfold packed residual
  omega

private theorem payload_lt {q u : Nat → Nat} {h j : Nat} (hp : 0<q j) (hv : Valid q u h) :
    u j<q j := by
  by_cases x : j<h
  · exact (hv.1 j x).2
  · rw [hv.2 j (by omega)]; exact hp

private theorem residual_lt {q u v : Nat → Nat} {a b j : Nat} (pos : 0<q j)
    (hu : Valid q u a) (hv : Valid q v b) : residual q u v b j<radix q j := by
  have pu:=payload_lt pos hu
  have pv:=payload_lt pos hv
  by_cases m : marker j
  · have small:=bit_lt (b-1) (j+1).log2
    have casesBit : bit (b-1) (j+1).log2=0 ∨ bit (b-1) (j+1).log2=1 := by omega
    rcases casesBit with z|z <;> simp [residual,tag,radix,m,z] <;> omega
  · simp [residual,tag,radix,m]; omega

private theorem split_digit {n f g a b : Nat} (lf : f<n) (lg : g<n)
    (same : f+n*a=g+n*b) : f=g ∧ a=b := by
  have ab : a=b := by
    by_cases l : a<b
    · have h:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt l)
      rw [Nat.mul_succ] at h; omega
    · by_cases r : b<a
      · have h:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt r)
        rw [Nat.mul_succ] at h; omega
      · omega
  rw [ab] at same
  exact ⟨by omega,ab⟩

private theorem reads_tag (h t : Nat) : tag h (2^t-1)=bit (h-1) t := by
  have hp : 0<(2:Nat)^t := Nat.pow_pos (by decide)
  have eq : (2:Nat)^t-1+1=2^t := by omega
  simp [tag,marker,eq]

private theorem bits_unique (n a b : Nat) (ha : a<2^n) (hb : b<2^n)
    (same : ∀ j, bit a j=bit b j) : a=b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    have half (k : Nat) (h : k<2^(n+1)) : k/2<2^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<2)]
      simpa [Nat.pow_succ] using h
    have up:=ih (a/2) (b/2) (half a ha) (half b hb) (fun j => same (j+1))
    have low:=same 0
    change a%2=b%2 at low
    omega

/-- For sorted pairs, the new scalar relation preserves the two positive heights
and every sum of positive payloads, in both directions. -/
theorem pair_iff {q u v w x : Nat → Nat} {a b c d : Nat} (pos : ∀ j, 0<q j)
    (hu : Valid q u a) (hv : Valid q v b) (hw : Valid q w c) (hx : Valid q x d)
    (ba : b≤a) (dc : d≤c) (pb : 0<b) (pd : 0<d) :
    word q u a+word q v b=word q w c+word q x d ↔
      a=c ∧ b=d ∧ ∀ j, u j+v j=w j+x j := by
  constructor
  · intro same
    obtain rfl := max_height pos hu hv hw hx ba dc same
    rw [split_sum hv ba,split_sum hx dc] at same
    have eq : prefixValue (radix q) (residual q u v b) a=prefixValue (radix q) (residual q w x d) a := by omega
    have cols:=unique_prefix a (fun j _ => residual_lt (pos j) hu hv)
      (fun j _ => residual_lt (pos j) hw hx) eq
    have all (j : Nat) : u j+v j=w j+x j ∧ tag b j=tag d j := by
      by_cases before : j<a
      · have pu:=payload_lt (pos j) hu
        have pv:=payload_lt (pos j) hv
        have pw:=payload_lt (pos j) hw
        have px:=payload_lt (pos j) hx
        exact split_digit (n:=2*q j) (by omega) (by omega) (cols j before)
      · have ha : a≤j := by omega
        simp [hu.2 j ha,hw.2 j ha,hv.2 j (by omega),hx.2 j (by omega),
          top_tag (show b≤j+1 by omega),top_tag (show d≤j+1 by omega)]
    have packedBits (t : Nat) : bit (b-1) t=bit (d-1) t := by
      simpa only [reads_tag] using (all (2^t-1)).2
    have upper : b+d<2^(b+d) := Nat.lt_two_pow_self
    have short:=bits_unique (b+d) (b-1) (d-1) (by omega) (by omega) packedBits
    exact ⟨rfl,by omega,fun j => (all j).1⟩
  · rintro ⟨rfl,rfl,columns⟩
    rw [split_sum hv ba,split_sum hx dc]
    have eq := prefix_same (radix q) (residual q u v b) (residual q w x b) a
      (fun j _ => by simp only [residual,columns j])
    rw [eq]

end DenseSidon.MixedRadix.BinaryHeight
#print axioms DenseSidon.MixedRadix.BinaryHeight.pair_iff
