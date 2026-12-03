import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

noncomputable section
namespace MO387302.Gauge
open Matrix

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Channels (n : ℕ) := Matrix (Fin 2) (Fin 2) (M n)

def indexEquiv (n : ℕ) : Fin 2 × Fin n ≃ Fin (n * 2) :=
  (Equiv.prodComm (Fin 2) (Fin n)).trans finProdFinEquiv

def flatten {n : ℕ} : Channels n ≃ₐ[ℝ] M (n*2) :=
  (Matrix.compAlgEquiv _ _ _ _).trans (Matrix.reindexAlgEquiv ℝ ℝ (indexEquiv n))

@[simp] theorem flatten_entry {n : ℕ} (Z : Channels n) (s t : Fin 2) (i j : Fin n) :
    flatten Z (indexEquiv n (s,i)) (indexEquiv n (t,j)) = Z s t i j := by
  change Z ((indexEquiv n).symm (indexEquiv n (s,i))).1
    ((indexEquiv n).symm (indexEquiv n (t,j))).1
    ((indexEquiv n).symm (indexEquiv n (s,i))).2
    ((indexEquiv n).symm (indexEquiv n (t,j))).2 = _
  simp

def rot (n : ℕ) : Channels n := !![3,1;-1,3]
def rotT (n : ℕ) : Channels n := !![3,-1;1,3]
def mixL {n : ℕ} (Z : Channels n) : Channels n := (1/10 : ℝ) • (rot n * Z * rotT n)
def mixU {n : ℕ} (Z : Channels n) : Channels n := (1/10 : ℝ) • (rotT n * Z * rot n)
def coupled {n : ℕ} (A : M n) : Channels n :=
  !![(5/4 : ℝ) • A, (3/4 : ℝ) • (1 : M n); (-3/4 : ℝ) • (1 : M n), (-5/4 : ℝ) • A]

end MO387302.Gauge
