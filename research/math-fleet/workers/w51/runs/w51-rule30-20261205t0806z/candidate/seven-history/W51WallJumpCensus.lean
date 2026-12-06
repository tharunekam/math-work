import W51WallJumpLanguage

/-! Count the finite seeds whose next k accelerated blocks all use
the stationary comparison with depths 3, 5, 7, or 9. At precision
10k the count is exactly 85^k. Each block choice with temporal width
4, 6, 8, or 10 leaves respectively 64, 16, 4, or 1 free extensions
in one ten-bit budget. The proof accounts for every suffix and shows
disjointness in the original integer coordinates. -/
namespace W51.WallJumpCensus

open W51.WallTwoPhaseJump W51.WallJumpLanguage

inductive Path : Nat → Type where
  | start : Path 0
  | three : Path k → Path (k+1)
  | five : Path k → Path (k+1)
  | seven : Path k → Path (k+1)
  | nine : Path k → Path (k+1)

def blocks : {k : Nat} → Path k → List Block
  | _,.start => []
  | _,.three x => (3,false)::blocks x
  | _,.five x => (5,false)::blocks x
  | _,.seven x => (7,false)::blocks x
  | _,.nine x => (9,false)::blocks x

theorem legal {k : Nat} (a : Path k) : ∀ b∈blocks a, 3≤b.1 ∧ b.1%2=1 := by
  induction a with
  | start => simp [blocks]
  | three a ih => simpa [blocks] using ih
  | five a ih => simpa [blocks] using ih
  | seven a ih => simpa [blocks] using ih
  | nine a ih => simpa [blocks] using ih

theorem room {k : Nat} (a : Path k) : width (blocks a)≤10*k := by
  induction a <;> simp only [blocks,width,Nat.mul_succ] <;> omega

private theorem length_eq {k : Nat} (a : Path k) : (blocks a).length=k := by
  induction a <;> simp_all [blocks]

private theorem injective {k : Nat} (a b : Path k) (eq : blocks a=blocks b) : a=b := by
  induction a with
  | start => cases b; rfl
  | three a ih => cases b <;> simp_all [blocks]
  | five a ih => cases b <;> simp_all [blocks]
  | seven a ih => cases b <;> simp_all [blocks]
  | nine a ih => cases b <;> simp_all [blocks]

private theorem determined (n : Nat) (a b : List Block) (same : a.length=b.length)
    (ha : follows n a) (hb : follows n b) : a=b := by
  induction a generalizing n b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp at same
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨fx,ax⟩ := ha
      obtain ⟨fy,ay⟩ := hb
      have head : x=y := Prod.ext (fx.2.2.symm.trans fy.2.2) (fx.1.symm.trans fy.1)
      have tail := ih (jump n) ys (by simpa using same) ax ay
      rw [head,tail]

theorem disjoint {k : Nat} (n : Nat) (a b : Path k) (ha : follows n (blocks a))
    (hb : follows n (blocks b)) : a=b :=
  injective a b (determined n _ _ (by rw [length_eq,length_eq]) ha hb)

def budget {k : Nat} (a : Path k) := 10*k-width (blocks a)
def size {k : Nat} (a : Path k) := 2^(budget a)
def label (n L : Nat) := W51.SevenHistory.pack (signal n) L 0

private theorem label_iff (n L r : Nat) (bound : r<2^L) :
    label n L=r ↔ observe n r.testBit L := by
  have low (j : Nat) (small : j<L) : (label n L).testBit j=signal n j := by
    simpa only [label,Nat.zero_add] using W51.SevenHistory.packed_value (signal n) L 0 j small
  constructor
  · intro eq j small
    rw [←low j small,eq]
  · intro reads
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases small : j<L
    · exact (low j small).trans (reads j small)
    · have power : 2^L≤2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
      have packed : label n L<2^L := W51.SevenHistory.packed_bound _ _ _
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le packed power),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound power)]

/-- Every one of the size(a) suffix labels has a unique seed of the
full ten-k-bit precision on this path. Every seed following the path
has such a label by the ordinary packed-word bound. -/
theorem class_exact {k : Nat} (a : Path k) (r : Fin (size a)) :
    ∃ n, (n<2^(10*k) ∧ follows n (blocks a) ∧ label (after n (blocks a)) (budget a)=r.val) ∧
      ∀ m, (m<2^(10*k) ∧ follows m (blocks a) ∧ label (after m (blocks a)) (budget a)=r.val) → m=n := by
  have bind : width (blocks a)+budget a=10*k := by
    have ok := room a
    unfold budget
    omega
  obtain ⟨n,⟨bound,yes,reads⟩,unique⟩ := all_itineraries (blocks a) r.val.testBit (budget a) (legal a)
  rw [bind] at bound unique
  refine ⟨n,⟨bound,yes,(label_iff _ _ _ r.isLt).mpr reads⟩,?_⟩
  rintro m ⟨small,fit,code⟩
  exact unique m ⟨small,fit,(label_iff _ _ _ r.isLt).mp code⟩

theorem label_bound {k : Nat} (a : Path k) (n : Nat) :
    label (after n (blocks a)) (budget a)<size a := W51.SevenHistory.packed_bound _ _ _

def total : (k : Nat) → (Path k → Nat) → Nat
  | 0,f => f .start
  | k+1,f => total k (fun x => f (.three x)) + total k (fun x => f (.five x)) +
      total k (fun x => f (.seven x)) + total k (fun x => f (.nine x))

private theorem scaled (k c : Nat) (f : Path k → Nat) :
    total k (fun x => c*f x)=c*total k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [total,ih,Nat.mul_add]

private theorem budgets {k : Nat} (a : Path k) :
    size (.three a)=64*size a ∧ size (.five a)=16*size a ∧
    size (.seven a)=4*size a ∧ size (.nine a)=size a := by
  have fit := room a
  have ex (l : Nat) (hl : l≤10) :
      2^(10*(k+1)-(l+width (blocks a)))=2^(10-l)*size a := by
    rw [show 10*(k+1)-(l+width (blocks a))=(10-l)+budget a by
      unfold budget; rw [Nat.mul_succ]; omega,Nat.pow_add] <;> rfl
  exact ⟨ex 4 (by decide),ex 6 (by decide),ex 8 (by decide),
    (ex 10 (by decide)).trans (Nat.one_mul _)⟩

/-- The disjoint classes of well-formed stationary itineraries at
precision 10*k contain precisely 85^k integers in total. -/
theorem exact_census (k : Nat) : total k size=85^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change total k (fun x => size (.three x)) + total k (fun x => size (.five x)) +
      total k (fun x => size (.seven x)) + total k (fun x => size (.nine x))=85^(k+1)
    rw [show (fun x : Path k => size (.three x))=(fun x => 64*size x) by funext x; exact (budgets x).1,
      show (fun x : Path k => size (.five x))=(fun x => 16*size x) by funext x; exact (budgets x).2.1,
      show (fun x : Path k => size (.seven x))=(fun x => 4*size x) by funext x; exact (budgets x).2.2.1,
      show (fun x : Path k => size (.nine x))=(fun x => size x) by funext x; exact (budgets x).2.2.2,
      scaled,scaled,scaled,ih,Nat.pow_succ]
    omega

#print axioms legal
#print axioms room
#print axioms disjoint
#print axioms class_exact
#print axioms label_bound
#print axioms exact_census
end W51.WallJumpCensus
