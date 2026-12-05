import FleetHelpers.CopositiveLegal
import FleetHelpers.WeakBipartiteFour

noncomputable section
namespace FleetHelpers.FourCoverProgram
open Finset CopositiveFaces WeakBipartiteFour WeakBipartiteFourGraph

abbrev Index := Fin 63
abbrev Entry := Index × Nat

def members (s : Nat) : Finset Index := univ.filter fun i=>s.testBit i.val=true
def Pos (s : Nat) := nonnegative matrix (members s)
def Cov (s : Nat) := CopositiveLegal.correct matrix (members s)

theorem symmetry (i j : Index) : matrix i j=matrix j i := by
  unfold matrix
  rw [coeff_symmetric i j]

theorem diagonal (i : Index) : 0<matrix i i := by
  unfold matrix
  exact_mod_cast coeff_positive i

def vector : List Entry→Index→ℝ
  | [],_ => 0
  | (g,n)::r,j => (if j=g then (n:ℝ) else 0)+vector r j

def sparse : List Entry→Index→Int
  | [],_ => 0
  | (g,n)::r,i => coeff i g*(n:Int)+sparse r i

theorem vector_nonnegative (W : List Entry) (i : Index) : 0≤vector W i := by
  induction W with
  | nil => exact le_refl 0
  | cons p r ih =>
    rcases p with ⟨g,n⟩
    apply add_nonneg _ ih
    split <;> first | exact Nat.cast_nonneg _ | exact le_refl 0

theorem vector_absent (W : List Entry) (i : Index) (absent : ∀ p∈W,i≠p.1) :
    vector W i=0 := by
  induction W with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨g,n⟩
    have ng := absent (g,n) List.mem_cons_self
    have rest := ih (fun p hp=>absent p (List.mem_cons_of_mem _ hp))
    simp only [vector,ng,if_false,zero_add,rest]

theorem vector_has_entry (W : List Entry) {i : Index} (hi : 0<vector W i) :
    ∃ p∈W,p.1=i := by
  by_contra! miss
  have z := vector_absent W i (fun p hp=>Ne.symm (miss p hp))
  linarith only [hi,z]

theorem sparse_agrees (W : List Entry) (i : Index) :
    row matrix (vector W) i=(sparse W i:ℝ) := by
  induction W with
  | nil => simp [sparse,vector,row]
  | cons p r ih =>
    rcases p with ⟨g,n⟩
    unfold row at ih ⊢
    simp only [sparse,vector,mul_add,sum_add_distrib,ih,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    simp [mul_ite,matrix]

theorem zero : Pos 0 := by
  have h : members 0=∅ := by ext i; simp [members]
  unfold Pos
  rw [h]
  exact empty _

/-- One sparse integer direction and every one of its positive faces. -/
theorem positive (s : Nat) (g : Index) (n : Nat) (rest : List Entry)
    (first : 0<n) (inside : ∀ p∈(g,n)::rest,s.testBit p.1.val=true)
    (rows : ∀ i : Index,s.testBit i.val=true→0≤sparse ((g,n)::rest) i)
    (faces : ∀ p∈(g,n)::rest,nonnegative matrix ((members s).erase p.1)) : Pos s := by
  let W := (g,n)::rest
  apply positive_direction matrix symmetry (members s) (vector W) (vector_nonnegative W)
  · intro i hi
    apply vector_absent W i
    intro p hp eq
    apply hi
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [eq] using inside p hp⟩
  · refine ⟨g,?_⟩
    have pos : 0<(n:ℝ) := by exact_mod_cast first
    have nn := vector_nonnegative rest g
    change 0<(if g=g then (n:ℝ) else 0)+vector rest g
    simpa only [if_true] using add_pos_of_pos_of_nonneg pos nn
  · intro i hi
    rw [sparse_agrees]
    exact_mod_cast rows i (mem_filter.mp hi).2
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := vector_has_entry W hi
    exact faces p hp

theorem bounded (s : Nat) (ok : Pos s) : Cov s :=
  CopositiveLegal.of_nonnegative ok

theorem complete (ok : Cov (2^63-1)) : nonnegative matrix univ := by
  have all : members (2^63-1)=univ := by decide +kernel
  unfold Cov at ok
  rw [all] at ok
  exact CopositiveLegal.complete matrix symmetry diagonal ok

end FleetHelpers.FourCoverProgram
