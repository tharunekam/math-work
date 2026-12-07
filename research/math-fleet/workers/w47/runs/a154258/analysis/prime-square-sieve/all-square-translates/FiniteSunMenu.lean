module
prelude
public import FiniteSunUpper
public import Init.Data.List.Lemmas
public import Init.Data.Bool
public import Init.RCases

@[expose] public section
namespace SunA154258.FiniteMenu
open FiniteUpper

/-- A nested conjunction certifying every member of a concrete menu. -/
def Every (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => P x ∧ Every P xs

theorem of_mem {P : Nat → Prop} {menu : List Nat} (known : Every P menu)
    {p : Nat} (member : p ∈ menu) : P p := by
  induction menu with
  | nil => cases member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with eq | tail
    · exact eq ▸ known.1
    · exact ih known.2 tail

/-- An eligible prime summand that is strictly smaller than the square center. -/
def Below (f : Nat → Nat) (prime : Nat → Prop) (m h : Nat) : Prop :=
  ∃ p s t, prime p ∧ p%2=1 ∧ 1<s ∧ 1<t ∧ (f s % 2=1 ∨ f t % 2=1) ∧
    p+f s+(f t)^2=m^2+h ∧ p<m^2

def check (m columns : Nat) (menu : List Nat) (rows : Array (Nat × Nat)) (i j : Nat) : Bool :=
  let origin := value i + (value j)^2
  let pair := rows[i*columns+j]?.getD (0,0)
  let p := m^2+origin-value pair.1-(value pair.2)^2
  decide (1<i → 1<j → (value i%2=1 ∨ value j%2=1) → origin≤2*m →
    p ∈ menu ∧ p%2=1 ∧ 1<pair.1 ∧ 1<pair.2 ∧
    (value pair.1%2=1 ∨ value pair.2%2=1) ∧ p+value pair.1+(value pair.2)^2=m^2+origin ∧ p<m^2)

/-- A verified prime menu covers every pair of original indices in the square shell. -/
theorem shell (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (prime : Nat → Prop)
    (m rows columns : Nat) (menu : List Nat) (table : Array (Nat × Nat))
    (known : ∀ p, p ∈ menu → prime p) (rb : 2*m<value rows)
    (cb : 2*m<value columns * value columns)
    (cert : ∀ i : Fin rows, ∀ j : Fin columns, check m columns menu table i.val j.val = true)
    (i j : Nat) (hi : 1<i) (hj : 1<j) (eligible : f i%2=1 ∨ f j%2=1)
    (bound : f i+(f j)^2≤2*m) : Below f prime m (f i+(f j)^2) := by
  rw [agrees f z o rec i, agrees f z o rec j] at eligible bound ⊢
  have ib : i<rows := by
    by_cases h : rows≤i
    · have v:=monotone h
      omega
    · omega
  have jb : j<columns := by
    by_cases h : columns≤j
    · have v:=Nat.mul_le_mul (monotone h) (monotone h)
      rw [Nat.pow_two] at bound
      omega
    · omega
  have row:=cert ⟨i,ib⟩ ⟨j,jb⟩
  simp only [check, decide_eq_true_eq] at row
  obtain ⟨mem,odd,hs,ht,parity,eq,cap⟩ := row hi hj eligible bound
  refine ⟨_, _, _, known _ mem, odd, hs, ht, ?_, ?_, cap⟩
  · simpa only [agrees f z o rec] using parity
  · simpa only [agrees f z o rec] using eq

#print axioms shell
end SunA154258.FiniteMenu
