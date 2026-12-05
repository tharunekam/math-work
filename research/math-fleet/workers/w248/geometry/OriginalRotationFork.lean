import OMAStatements.S_mo_515077

open scoped MatrixGroups
open OMA.S_mo_515077

namespace CayleyGrowth.OriginalRotationFork

inductive Letter
  | s | si | t | ti
  deriving DecidableEq

open Letter

def matrix : Letter → SL(2, ℤ)
  | s => ModularGroup.S
  | si => ModularGroup.S⁻¹
  | t => ModularGroup.T
  | ti => ModularGroup.T⁻¹

def atLevel (n : ℕ) (a : Letter) : SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (matrix a)

def IsTranslation (a : Letter) := a = t ∨ a = ti
def IsRotation (a : Letter) := a = s ∨ a = si

inductive Rewrite
  | cancel (step keep : Letter)
  | finish (step x y z : Letter)

def choose : Letter → Letter → Rewrite
  | a, t => .cancel ti a
  | a, ti => .cancel t a
  | t,s => .finish t s ti si
  | t,si => .finish t s ti s
  | ti,s => .finish ti s t s
  | ti,si => .finish ti s t si
  | s,s => .finish t t s s
  | s,si => .finish t t s si
  | si,s => .finish t t si s
  | si,si => .finish t t si si

private theorem table (a b : Letter) :
    match choose a b with
    | .cancel e k => IsTranslation e ∧ matrix a * matrix b * matrix e = matrix k
    | .finish e x y z => IsTranslation e ∧ IsRotation z ∧
        matrix a * matrix b * matrix e = matrix x * matrix y * matrix z := by
  cases a <;> cases b <;> simp only [choose,IsTranslation,IsRotation,matrix]
  all_goals decide +kernel

private theorem listed (n : ℕ) (a : Letter) : atLevel n a ∈ generators n := by
  cases a <;> simp [atLevel,matrix,generators,map_inv]

private theorem decode {n : ℕ} {a : SL(2,ZMod n)} (h : a ∈ generators n) :
    ∃ b : Letter, atLevel n b = a := by
  simp only [generators,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h|h|h|h
  · exact ⟨s,h.symm⟩
  · exact ⟨si, by simpa [atLevel,matrix,map_inv] using h.symm⟩
  · exact ⟨t,h.symm⟩
  · exact ⟨ti, by simpa [atLevel,matrix,map_inv] using h.symm⟩

private theorem last_two {α : Type} (w : List α) (h : 2 ≤ w.length) :
    ∃ u a b, w = u ++ [a,b] := by
  cases hr : w.reverse with
  | nil =>
    have hz : w.length = 0 := by
      simpa only [List.length_reverse, List.length_nil] using congrArg List.length hr
    omega
  | cons b z =>
    cases z with
    | nil =>
      have hz : w.length = 1 := by
        simpa only [List.length_reverse, List.length_cons, List.length_nil] using congrArg List.length hr
      omega
    | cons a u =>
      exact ⟨u.reverse,a,b, by simpa using congrArg List.reverse hr⟩

def RotationPredecessor (n : ℕ) (g : SL(2,ZMod n)) (d : ℕ) : Prop :=
  ∃ q a, HasWordOfLength n q d ∧ IsRotation a ∧ q * atLevel n a = g

/-- The two distinct translating children of a common predecessor cannot both
lack a rotation-ending shortest word.  The hypothesis excludes the one-step
shortening of either child and refers to the original registered word predicate. -/
theorem translating_fork {n k : ℕ} {p : SL(2,ZMod n)}
    (wp : HasWordOfLength n p (k+2))
    (short : ∀ e, IsTranslation e → ¬HasWordOfLength n (p * atLevel n e) (k+1)) :
    ∃ e, IsTranslation e ∧ RotationPredecessor n (p * atLevel n e) (k+2) := by
  obtain ⟨w, hw, hm, hp⟩ := wp
  obtain ⟨u, aa, bb, rfl⟩ := last_two w (by omega)
  have hu : u.length = k := by simpa using hw
  have ul : ∀ x ∈ u, x ∈ generators n := by
    intro x hx
    exact hm x (List.mem_append_left _ hx)
  obtain ⟨a,rfl⟩ := decode (hm aa (by simp))
  obtain ⟨b,rfl⟩ := decode (hm bb (by simp))
  have hprod : u.prod * atLevel n a * atLevel n b = p := by
    simpa [List.prod_append,mul_assoc] using hp
  let f : SL(2, ℤ) →* SL(2, ZMod n) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n))
  have facts := table a b
  cases h : choose a b with
  | cancel e c =>
    rw [h] at facts
    obtain ⟨he,hc⟩ := facts
    have hc' : atLevel n a * atLevel n b * atLevel n e = atLevel n c := by
      simpa [atLevel,map_mul,f] using congrArg f hc
    apply False.elim
    apply short e he
    refine ⟨u ++ [atLevel n c], by simp [hu], ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with hin|hin
      · exact ul _ hin
      · obtain rfl := List.mem_singleton.mp hin
        exact listed n c
    · simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      rw [←hprod]
      simpa only [mul_assoc] using congrArg (fun v => u.prod*v) hc'.symm
  | finish e x y z =>
    rw [h] at facts
    obtain ⟨he,hz,hf⟩ := facts
    have hf' : atLevel n a * atLevel n b * atLevel n e =
        atLevel n x * atLevel n y * atLevel n z := by
      simpa [atLevel,map_mul,f] using congrArg f hf
    refine ⟨e,he,u.prod * atLevel n x * atLevel n y,z,?_,hz,?_⟩
    · refine ⟨u ++ [atLevel n x,atLevel n y], by simp [hu],?_,by simp [mul_assoc]⟩
      intro a ha
      rcases List.mem_append.mp ha with hu'|ht
      · exact ul _ hu'
      · simp at ht
        rcases ht with rfl|rfl
        · exact listed n x
        · exact listed n y
    · rw [←hprod]
      simpa only [mul_assoc] using congrArg (fun v => u.prod*v) hf'.symm

end CayleyGrowth.OriginalRotationFork

#print axioms CayleyGrowth.OriginalRotationFork.translating_fork
