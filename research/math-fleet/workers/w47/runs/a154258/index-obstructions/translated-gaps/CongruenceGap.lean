module
public import TernaryProduct
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section
namespace A154258.Gaps

/-- A pair of forbidden residue classes with a common positive modulus.
Repeated entries allow one class; none allows zero classes. -/
structure Layer where
  period : Nat
  positive : 0 < period
  cuts : Option (Nat × Nat)

def Layer.safe (l : Layer) (n : Nat) : Prop :=
  match l.cuts with
  | none => True
  | some (a,b) => n % l.period ≠ a % l.period ∧ n % l.period ≠ b % l.period

def Layer.root (l : Layer) : ℂ := Complex.exp (2 * Real.pi * Complex.I / l.period)

theorem Layer.primitive (l : Layer) : IsPrimitiveRoot l.root l.period :=
  Complex.isPrimitiveRoot_exp l.period l.positive.ne'

theorem Layer.pow_mod (l : Layer) (n : Nat) : l.root^n = l.root^(n%l.period) := by
  calc
    l.root^n = l.root^(n%l.period + l.period*(n/l.period)) :=
      congrArg (fun j : Nat => l.root^j) (Nat.mod_add_div n l.period).symm
    _ = _ := by simp [pow_add,pow_mul,l.primitive.pow_eq_one]

theorem Layer.eq_iff (l : Layer) (i j : Nat) :
    l.root^i = l.root^j ↔ i%l.period = j%l.period := by
  rw [l.pow_mod i,l.pow_mod j]
  exact ⟨l.primitive.pow_inj (Nat.mod_lt _ l.positive) (Nat.mod_lt _ l.positive),
    congrArg (fun a : Nat => l.root^a)⟩

def Layer.terms (l : Layer) : Terms ℂ :=
  match l.cuts with
  | none => [(1,1)]
  | some (a,b) => [(l.root^2,1),(l.root,-(l.root^a+l.root^b)),(1,l.root^a*l.root^b)]

theorem Layer.size (l : Layer) : l.terms.length ≤ 3 := by
  cases h : l.cuts with
  | none => simp [Layer.terms,h]
  | some ab => rcases ab with ⟨a,b⟩; simp [Layer.terms,h]

theorem Layer.units (l : Layer) : ∀ u ∈ l.terms, u.1 ≠ 0 := by
  have rootNZ := (l.primitive.isUnit l.positive.ne').ne_zero
  cases h : l.cuts with
  | none => simp [Layer.terms,h]
  | some ab => rcases ab with ⟨a,b⟩; simp [Layer.terms,h,rootNZ]

theorem Layer.eval_safe (l : Layer) (n : Nat) : eval l.terms n ≠ 0 ↔ l.safe n := by
  cases h : l.cuts with
  | none => simp [Layer.terms,Layer.safe,h,eval,evalTerms]
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have sq : (l.root^2)^n = (l.root^n)^2 := by
      rw [← pow_mul,← pow_mul,Nat.mul_comm 2 n]
    have factors : eval l.terms n = (l.root^n-l.root^a)*(l.root^n-l.root^b) := by
      simp [Layer.terms,h,eval,evalTerms,sq]
      <;> ring
    rw [factors]
    simp [Layer.safe,h,mul_ne_zero_iff,sub_ne_zero,l.eq_iff]

theorem product_safe (ls : List Layer) (n : Nat) :
    (ls.map (fun l => eval l.terms n)).prod ≠ 0 ↔ ∀ l ∈ ls, l.safe n := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [mul_ne_zero_iff,Layer.eval_safe,ih]

/-- A nonempty complement of k pairs of residue classes contains a point
among every 3^k consecutive natural numbers, regardless of the moduli. -/
theorem two_class_gap (ls : List Layer) (seed : ∃ j, ∀ l ∈ ls, l.safe j) (start : Nat) :
    ∃ i < 3^ls.length, ∀ l ∈ ls, l.safe (start+i) := by
  let fs := ls.map Layer.terms
  have transfer (j : Nat) :
      (fs.map (fun f => eval f j)).prod ≠ 0 ↔ ∀ l ∈ ls, l.safe j := by
    simpa only [fs,List.map_map,Function.comp_def] using product_safe ls j
  have small (f : Terms ℂ) (hf : f ∈ fs) : f.length ≤ 3 := by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
    exact l.size
  have units (f : Terms ℂ) (hf : f ∈ fs) : ∀ u ∈ f, u.1 ≠ 0 := by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
    exact l.units
  obtain ⟨j,hj⟩ := seed
  obtain ⟨i,hi,good⟩ := product_gap fs small units ⟨j,(transfer j).mpr hj⟩ start
  exact ⟨i,by simpa only [fs,List.length_map] using hi,(transfer _).mp good⟩

end A154258.Gaps
end
#print axioms A154258.Gaps.two_class_gap
