import SparseHeightTags

/-! A single binary column stores height minus one. Although pair addition can
carry internally, the last active payload is positive and lies below half of
its radix. The scalar pair sum therefore determines the maximum height. -/
namespace DenseSidon.MixedRadix.BinaryHeight

open HeightTags (marker bit bit_lt bit_eq_zero)

def radix (q : Nat → Nat) (j : Nat) := 2*q j*(if marker j then 2 else 1)
def tag (h j : Nat) := if marker j then bit (h-1) (j+1).log2 else 0
def packed (q u : Nat → Nat) (h j : Nat) := u j + 2*q j*tag h j

def places (r : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => places r k * r k

def prefixValue (r d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixValue r d k + places r k * d k

def word (q u : Nat → Nat) (h : Nat) := prefixValue (radix q) (packed q u h) h

def Valid (q u : Nat → Nat) (h : Nat) : Prop :=
  (∀ j, j<h → 0<u j ∧ u j<q j) ∧ (∀ j, h≤j → u j=0)

theorem top_tag {h j : Nat} (hj : h≤j+1) : tag h j=0 := by
  by_cases m : marker j
  · have e : 2^(j+1).log2=j+1 := m
    have bound : h-1<2^(j+1).log2 := by omega
    simp [tag,m,bit_eq_zero bound]
  · simp [tag,m]

theorem radix_lower (q : Nat → Nat) (j : Nat) : 2*q j ≤ radix q j := by
  by_cases m : marker j <;> simp [radix,m] <;> omega

theorem packed_lt {q u : Nat → Nat} {h j : Nat} (pos : 0<q j)
    (hv : Valid q u h) : packed q u h j < radix q j := by
  have hu : u j<q j := by
    by_cases hi : j<h
    · exact (hv.1 j hi).2
    · rw [hv.2 j (by omega)]; exact pos
  by_cases m : marker j
  · have b:=bit_lt (h-1) (j+1).log2
    have bitChoice : bit (h-1) (j+1).log2=0 ∨ bit (h-1) (j+1).log2=1 := by omega
    rcases bitChoice with z|z <;> simp [packed,tag,radix,m,z] <;> omega
  · simp [packed,tag,radix,m]; omega

theorem places_pos {r : Nat → Nat} (hr : ∀ j, 0<r j) (k : Nat) : 0<places r k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (hr k)

theorem places_mono {r : Nat → Nat} (hr : ∀ j, 0<r j) {i j : Nat} (le : i≤j) :
    places r i≤places r j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i
      exact Nat.le_refl _
    · have h:=ih (show i≤j by omega)
      have step:=Nat.mul_le_mul_left (places r j) (show 1≤r j from hr j)
      simp only [Nat.mul_one] at step
      exact Nat.le_trans h step

theorem prefix_lt {r d : Nat → Nat} (k : Nat) (bound : ∀ j, j<k → d j<r j) :
    prefixValue r d k < places r k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have low:=ih (fun j hj => bound j (by omega))
    have room:=Nat.mul_le_mul_left (places r k) (Nat.succ_le_of_lt (bound k (by omega)))
    rw [Nat.mul_succ] at room
    change prefixValue r d k+places r k*d k<places r k*r k
    omega

theorem lower_word {q u : Nat → Nat} {k : Nat} (hv : Valid q u (k+1)) :
    places (radix q) k ≤ word q u (k+1) := by
  have top:=top_tag (h:=k+1) (j:=k) (Nat.le_refl _)
  have pos: 1≤u k := (hv.1 k (by omega)).1
  have p:=Nat.mul_le_mul_left (places (radix q) k) pos
  simp only [Nat.mul_one] at p
  simp only [word,prefixValue,packed,top,Nat.mul_zero,Nat.add_zero]
  omega

theorem half_word {q u : Nat → Nat} {h : Nat} (pos : ∀ j, 0<q j)
    (hv : Valid q u h) : 2*word q u h<places (radix q) h := by
  cases h with
  | zero => exact Nat.zero_lt_one
  | succ k =>
    let v:=places (radix q) k
    have low := prefix_lt (r:=radix q) (d:=packed q u (k+1)) k
      (fun j _ => packed_lt (pos j) hv)
    have top:=top_tag (h:=k+1) (j:=k) (Nat.le_refl _)
    have upper: u k<q k := (hv.1 k (by omega)).2
    have cap:=radix_lower q k
    have room:=Nat.mul_le_mul_left v (show (u k+1)*2 ≤ radix q k by omega)
    rw [←Nat.mul_assoc,Nat.mul_succ v (u k)] at room
    change 2*(prefixValue (radix q) (packed q u (k+1)) k+v*packed q u (k+1) k)<v*radix q k
    simp only [packed,top,Nat.mul_zero,Nat.add_zero]
    change prefixValue (radix q) (packed q u (k+1)) k<v at low
    omega

theorem sorted_upper {q u v : Nat → Nat} {h k : Nat} (pos : ∀ j, 0<q j)
    (hu : Valid q u h) (hv : Valid q v k) (hk : k≤h) :
    word q u h+word q v k<places (radix q) h := by
  have hr (j : Nat) : 0<radix q j := by have z:=radix_lower q j; have x:=pos j; omega
  have a:=half_word pos hu
  have b:=half_word pos hv
  have c:=places_mono hr hk
  omega

/-- In either sorted orientation the scalar pair sum recovers the larger height. -/
theorem max_height {q u v w x : Nat → Nat} {a b c d : Nat} (pos : ∀ j, 0<q j)
    (hu : Valid q u a) (hv : Valid q v b) (hw : Valid q w c) (hx : Valid q x d)
    (ba : b≤a) (dc : d≤c)
    (eq : word q u a+word q v b=word q w c+word q x d) : a=c := by
  have hr (j : Nat) : 0<radix q j := by have z:=radix_lower q j; have x:=pos j; omega
  have impossible {f g l m : Nat → Nat} {h i k j : Nat} (hf : Valid q f h)
      (hg : Valid q g i) (hl : Valid q l k) (ih : i≤h)
      (lt : h<k) (same : word q f h+word q g i=word q l k+word q m j) : False := by
    cases k with
    | zero => omega
    | succ k =>
      have up:=sorted_upper pos hf hg ih
      have order:=places_mono hr (show h≤k by omega)
      have lower:=lower_word hl
      omega
  by_cases lower : a<c
  · exact False.elim (impossible hu hv hw ba lower eq)
  · by_cases higher : c<a
    · exact False.elim (impossible hw hx hu dc higher eq.symm)
    · omega

end DenseSidon.MixedRadix.BinaryHeight
#print axioms DenseSidon.MixedRadix.BinaryHeight.half_word
#print axioms DenseSidon.MixedRadix.BinaryHeight.max_height
