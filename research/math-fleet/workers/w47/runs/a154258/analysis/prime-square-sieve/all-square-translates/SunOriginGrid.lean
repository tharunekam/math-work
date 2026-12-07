module
prelude
public import MaskedSunMenu

@[expose] public section
namespace SunA154258.OriginGrid
open FiniteUpper

def check (bound cols size : Nat) (offset : Nat → Nat) (indices : Array Nat) (i j : Nat) : Bool :=
  let k := indices[i*cols+j]?.getD size
  let h := value i+(value j)^2
  decide (1<i → 1<j → (value i%2=1 ∨ value j%2=1) → h≤bound → k<size ∧ offset k=h)

def checkUsing (fib : Nat → Nat) (bound cols size : Nat) (offset : Nat → Nat)
    (indices : Array Nat) (i j : Nat) : Bool :=
  let k := indices[i*cols+j]?.getD size
  let h := fib i+(fib j)^2
  decide (1<i → 1<j → (fib i%2=1 ∨ fib j%2=1) → h≤bound → k<size ∧ offset k=h)

theorem from_lookup {fib : Nat → Nat} {bound cols size : Nat} {offset : Nat → Nat}
    {indices : Array Nat} {i j : Nat} (vi : fib i=value i) (vj : fib j=value j)
    (cert : checkUsing fib bound cols size offset indices i j=true) :
    check bound cols size offset indices i j=true := by
  simpa only [checkUsing,check,vi,vj] using cert

/-- Every eligible pair of original Fibonacci indices has an entry in the common offset table. -/
theorem origin (bound rows cols size : Nat) (offset : Nat → Nat) (indices : Array Nat)
    (rb : bound<value rows) (cb : bound<value cols*value cols)
    (cells : ∀ i : Fin rows, ∀ j : Fin cols, check bound cols size offset indices i.val j.val=true)
    (i j : Nat) (hi : 1<i) (hj : 1<j) (par : value i%2=1 ∨ value j%2=1)
    (hh : value i+(value j)^2≤bound) :
    ∃ k, k<size ∧ offset k=value i+(value j)^2 := by
  have ilt : i<rows := by
    by_cases h : rows≤i
    · have le := monotone h
      omega
    · omega
  have jlt : j<cols := by
    by_cases h : cols≤j
    · have le := Nat.mul_le_mul (monotone h) (monotone h)
      rw [Nat.pow_two] at hh
      omega
    · omega
  have v := cells ⟨i,ilt⟩ ⟨j,jlt⟩
  simp only [check,decide_eq_true_eq] at v
  exact ⟨_,v hi hj par hh⟩

/-- Transfer a checked prefix of a prime menu to every eligible original pair in its square shell. -/
theorem from_prefix (m bound size width bits : Nat) (offset : Nat → Nat) (prime : Nat → Prop)
    (shell : ∀ i j, 1<i → 1<j → (value i%2=1 ∨ value j%2=1) → value i+(value j)^2≤bound →
      ∃ k, k<size ∧ offset k=value i+(value j)^2)
    (large : 2*m≤bound)
    (cut : ∀ k, k<size → offset k≤2*m → k<width)
    (full : bits &&& (2^width-1)=2^width-1)
    (cover : MaskedMenu.Covers offset (FiniteMenu.Below value prime m) bits)
    (i j : Nat) (hi : 1<i) (hj : 1<j) (par : value i%2=1 ∨ value j%2=1)
    (hh : value i+(value j)^2≤2*m) : FiniteMenu.Below value prime m (value i+(value j)^2) := by
  obtain ⟨k,small,eq⟩ := shell i j hi hj par (by omega)
  rw [← eq]
  exact MaskedMenu.prefix_sound full cover k (cut k small (eq ▸ hh))

#print axioms origin
#print axioms from_prefix
end SunA154258.OriginGrid
