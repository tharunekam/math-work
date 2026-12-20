prelude
import PrimeParabola
import BlockPrimes

namespace DenseSidon.Blocks
open DenseSidon.Greedy

private structure Prefix where
  mem : Nat → Prop
  bound : Nat
  positive_bounded : ∀ x, mem x → 0<x ∧ x≤bound
  sidon : Sidon mem

private noncomputable def nextP (s : Prefix) : Nat :=
  Classical.choose (unbounded_block_primes s.bound)

private theorem nextP_spec (s : Prefix) :
    s.bound<nextP s ∧ 2<nextP s ∧
    ∀ x y : Nat, nextP s∣x*y → nextP s∣x ∨ nextP s∣y :=
  Classical.choose_spec (unbounded_block_primes s.bound)

private noncomputable def extend (s : Prefix) : Prefix := by
  let p := nextP s
  let L := 2*p*p
  have spec := nextP_spec s
  have old : s.bound<p := spec.1
  have pp : 2<p := spec.2.1
  have pl : 2*p≤L := by
    have h := Nat.mul_le_mul_left (2*p) (show 1≤p by omega)
    simpa only [Nat.mul_one] using h
  have cutoff (x : Nat) (hx : primeBlock p x) : x+p<L := by
    obtain ⟨i,hi,rfl⟩ := hx
    exact parabola_bound hi
  have sep (x y : Nat) (hx : primeBlock p x) (hy : primeBlock p y) (lt : x<y) :
      x+s.bound<y := by
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    by_cases eq : i=j
    · subst j; omega
    by_cases low : i<j
    · have h := parabola_spacing (p:=p) (by omega) low; omega
    · have h := parabola_spacing (p:=p) (by omega) (show j<i by omega); omega
  refine ⟨appendAt s.mem (primeBlock p) L,L+L,?_,?_⟩
  · intro x hx
    rcases hx with hx | ⟨u,hu,rfl⟩
    · have := s.positive_bounded x hx; omega
    · have := cutoff _ hu; omega
  · exact sidon_appendAt (U:=L-p-1) s.sidon (primeBlock_sidon pp spec.2.2)
      (fun x hx => (s.positive_bounded x hx).2) (fun u hu => by have := cutoff u hu; omega)
      (by omega) (by omega) sep

private noncomputable def prefixes : Nat → Prefix
  | 0 => ⟨fun _ => False,0,fun _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩
  | n+1 => extend (prefixes n)

def cofinalSet (x : Nat) : Prop := ∃ n, (prefixes n).mem x

private theorem persists {n m x : Nat} (lt : n≤m) (hx : (prefixes n).mem x) :
    (prefixes m).mem x := by
  induction lt with
  | refl => exact hx
  | step i ih => exact Or.inl ih

theorem cofinalSet_sidon : Sidon cofinalSet := by
  rintro a b c d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ same
  let n := i+j+k+l
  exact (prefixes n).sidon _ _ _ _ (persists (by dsimp [n]; omega) hi)
    (persists (by dsimp [n]; omega) hj) (persists (by dsimp [n]; omega) hk)
    (persists (by dsimp [n]; omega) hl) same

private theorem bound_grows (n : Nat) : n≤(prefixes n).bound := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let p := nextP (prefixes n)
    have h : (prefixes n).bound < p := (nextP_spec _).1
    have hh := Nat.mul_le_mul_left (2*p) (show 1≤p by omega)
    change n+1≤2*p*p+(2*p*p)
    rw [Nat.mul_one] at hh
    omega

/-- Beyond each prescribed cutoff, p distinct positive members already occur
in [1,4p²]. The constant 4 is uniform over the entire increasing construction. -/
theorem square_root_witnesses (B : Nat) :
    ∃ p, B<p ∧ ∃ f : Nat → Nat, (∀ i, i<p → 0<f i ∧ f i≤4*p*p ∧ cofinalSet (f i)) ∧
      ∀ i j, i<p → j<p → f i=f j → i=j := by
  let s := prefixes B
  let p := nextP s
  let L := 2*p*p
  have big : s.bound<p := (nextP_spec s).1
  have positive : 2<p := (nextP_spec s).2.1
  have stage : B≤s.bound := bound_grows B
  have Lpos : 0<L := Nat.mul_pos (by omega : 0<2*p) (by omega)
  have twice : L+L=4*p*p := by
    dsimp [L]
    rw [show 4=2+2 by decide,Nat.add_mul,Nat.add_mul]
  refine ⟨p,by omega,fun i => L+parabola p i,?_,?_⟩
  · intro i hi
    have small := parabola_bound hi
    change parabola p i+p<L at small
    change 0<L+parabola p i ∧ L+parabola p i≤4*p*p ∧ cofinalSet (L+parabola p i)
    exact ⟨by omega,by omega,B+1,Or.inr ⟨parabola p i,⟨i,hi,rfl⟩,rfl⟩⟩
  · intro i j _ _ eq
    change L+parabola p i=L+parabola p j at eq
    by_cases lo : i<j
    · have := parabola_spacing (p:=p) (by omega) lo; omega
    by_cases hi : j<i
    · have := parabola_spacing (p:=p) (by omega) hi; omega
    omega

end DenseSidon.Blocks
#print axioms DenseSidon.Blocks.cofinalSet_sidon
#print axioms DenseSidon.Blocks.square_root_witnesses
