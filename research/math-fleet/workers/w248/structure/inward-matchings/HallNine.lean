import MeetInMiddle

namespace MO515077.HallNine

open OppositeParity MeetInMiddle

/-- Coordinates of actual signed right products modulo nine. -/
structure Mat where
  a : Fin 9
  b : Fin 9
  c : Fin 9
  d : Fin 9
  deriving DecidableEq, BEq, LawfulBEq

inductive Letter where
  | s | si | t | ti
  deriving DecidableEq

def step : Letter → Mat → Mat
  | .s,  ⟨a,b,c,d⟩ => ⟨b,-a,d,-c⟩
  | .si, ⟨a,b,c,d⟩ => ⟨-b,a,-d,c⟩
  | .t,  ⟨a,b,c,d⟩ => ⟨a,a+b,c,c+d⟩
  | .ti, ⟨a,b,c,d⟩ => ⟨a,b-a,c,d-c⟩

def inv : Letter → Letter
  | .s => .si
  | .si => .s
  | .t => .ti
  | .ti => .t

private theorem negneg : ∀ x : Fin 9, -(-x) = x := by decide
private theorem subadd : ∀ x y : Fin 9, x+(y-x) = y := by decide
private theorem addsub : ∀ x y : Fin 9, (x+y)-x = y := by decide

theorem undo (j : Letter) (q : Mat) : step (inv j) (step j q) = q := by
  cases q
  cases j <;> simp [step,inv,negneg,subadd,addsub]

def nbr (q : Mat) : List Mat := [step .s q,step .si q,step .t q,step .ti q]

theorem mem_nbr (j : Letter) (q : Mat) : step j q ∈ nbr q := by
  cases j <;> simp [nbr]

theorem symmetric {q z : Mat} (h : z ∈ nbr q) : q ∈ nbr z := by
  simp only [nbr,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  all_goals subst z
  · simpa only [undo] using mem_nbr (inv .s) (step .s q)
  · simpa only [undo] using mem_nbr (inv .si) (step .si q)
  · simpa only [undo] using mem_nbr (inv .t) (step .t q)
  · simpa only [undo] using mem_nbr (inv .ti) (step .ti q)

def one : Mat := ⟨1,0,0,1⟩

def run (q : Mat) : List Letter → Mat
  | [] => q
  | j::js => run (step j q) js

abbrev Walk := Word (fun a b : Mat => b ∈ nbr a)

theorem spelled (q : Mat) (w : List Letter) : Walk q (run q w) w.length := by
  induction w generalizing q with
  | nil => exact Word.empty
  | cons j js ih =>
    have a := Word.extend (Word.empty (E := fun x y : Mat => y ∈ nbr x) (root := q)) (mem_nbr j q)
    simpa only [run,List.length_cons,Nat.zero_add,Nat.one_add] using join a (ih (step j q))

abbrev At (q : Mat) (d : Nat) := Walk one q d ∧ ∀ k, k < d → ¬ Walk one q k

set_option maxRecDepth 64000
set_option maxHeartbeats 0

def x₁ : Mat := ⟨1,3,4,4⟩
def x₂ : Mat := ⟨2,8,0,5⟩
def x₃ : Mat := ⟨7,1,0,4⟩
def y₁ : Mat := ⟨1,2,4,0⟩
def y₂ : Mat := ⟨8,7,5,0⟩
def z₁ : Mat := ⟨3,8,4,5⟩
def z₂ : Mat := ⟨6,1,5,4⟩
def z₃ : Mat := ⟨1,4,4,8⟩
def z₄ : Mat := ⟨2,1,0,5⟩
def z₅ : Mat := ⟨2,6,0,5⟩
def z₆ : Mat := ⟨7,8,0,4⟩
def z₇ : Mat := ⟨7,3,0,4⟩

private theorem cut_x₁ : disjointBalls nbr 4 4 one x₁ = true := by decide
theorem exact_x₁ : At x₁ 9 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.si,.t,.t,.t]
  · intro k hk
    exact exclude nbr symmetric cut_x₁ (by omega)

private theorem cut_x₂ : disjointBalls nbr 4 4 one x₂ = true := by decide
theorem exact_x₂ : At x₂ 9 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.s,.t,.t,.si]
  · intro k hk
    exact exclude nbr symmetric cut_x₂ (by omega)

private theorem cut_x₃ : disjointBalls nbr 4 4 one x₃ = true := by decide
theorem exact_x₃ : At x₃ 9 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.s,.t,.t,.s]
  · intro k hk
    exact exclude nbr symmetric cut_x₃ (by omega)

private theorem cut_y₁ : disjointBalls nbr 3 4 one y₁ = true := by decide
theorem exact_y₁ : At y₁ 8 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.si,.t,.t]
  · intro k hk
    exact exclude nbr symmetric cut_y₁ (by omega)

private theorem cut_y₂ : disjointBalls nbr 3 4 one y₂ = true := by decide
theorem exact_y₂ : At y₂ 8 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.s,.t,.t]
  · intro k hk
    exact exclude nbr symmetric cut_y₂ (by omega)

private theorem cut_z₁ : disjointBalls nbr 4 4 one z₁ = true := by decide
theorem aboveEight_z₁ : ¬ Walk one z₁ 8 :=
  exclude nbr symmetric cut_z₁ (by decide)

private theorem cut_z₂ : disjointBalls nbr 4 4 one z₂ = true := by decide
theorem aboveEight_z₂ : ¬ Walk one z₂ 8 :=
  exclude nbr symmetric cut_z₂ (by decide)

private theorem cut_z₃ : disjointBalls nbr 4 4 one z₃ = true := by decide
theorem aboveEight_z₃ : ¬ Walk one z₃ 8 :=
  exclude nbr symmetric cut_z₃ (by decide)

private theorem cut_z₄ : disjointBalls nbr 4 4 one z₄ = true := by decide
theorem aboveEight_z₄ : ¬ Walk one z₄ 8 :=
  exclude nbr symmetric cut_z₄ (by decide)

private theorem cut_z₅ : disjointBalls nbr 4 4 one z₅ = true := by decide
theorem aboveEight_z₅ : ¬ Walk one z₅ 8 :=
  exclude nbr symmetric cut_z₅ (by decide)

private theorem cut_z₆ : disjointBalls nbr 4 4 one z₆ = true := by decide
theorem aboveEight_z₆ : ¬ Walk one z₆ 8 :=
  exclude nbr symmetric cut_z₆ (by decide)

private theorem cut_z₇ : disjointBalls nbr 4 4 one z₇ = true := by decide
theorem aboveEight_z₇ : ¬ Walk one z₇ 8 :=
  exclude nbr symmetric cut_z₇ (by decide)

/-- For these three distinct level-nine points the only possible level-eight
predecessors are y₁ and y₂. Each possible predecessor actually occurs. -/
theorem neighbors_at_eight {x y : Mat} (hx : x = x₁ ∨ x = x₂ ∨ x = x₃)
    (hxy : y ∈ nbr x) (hy : Walk one y 8) : y = y₁ ∨ y = y₂ := by
  rcases hx with rfl|rfl|rfl
  · change y ∈ [z₁,z₂,z₃,y₁] at hxy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxy
    rcases hxy with rfl|rfl|rfl|rfl
    · exact False.elim (aboveEight_z₁ hy)
    · exact False.elim (aboveEight_z₂ hy)
    · exact False.elim (aboveEight_z₃ hy)
    · exact Or.inl rfl
  · change y ∈ [y₂,y₁,z₄,z₅] at hxy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxy
    rcases hxy with rfl|rfl|rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact False.elim (aboveEight_z₄ hy)
    · exact False.elim (aboveEight_z₅ hy)
  · change y ∈ [y₁,y₂,z₆,z₇] at hxy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxy
    rcases hxy with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (aboveEight_z₆ hy)
    · exact False.elim (aboveEight_z₇ hy)

theorem distinct_upper : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by decide
theorem distinct_lower : y₁ ≠ y₂ := by decide

theorem actual_predecessors : y₁ ∈ nbr x₁ ∧ y₂ ∈ nbr x₂ ∧ y₂ ∈ nbr x₃ := by decide

#print axioms neighbors_at_eight
#print axioms exact_x₁
#print axioms exact_x₂
#print axioms exact_x₃
#print axioms exact_y₁
#print axioms exact_y₂

end MO515077.HallNine
