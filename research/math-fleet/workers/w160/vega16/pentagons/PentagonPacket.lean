import PairedSimplex

namespace W160Pentagon

open scoped BigOperators
open W160Interpolation W160VegaRounding

structure Point where
  left : Nat
  right : Nat
  leftNeighbors : Nat
  rightNeighbors : Nat
  bound : Nat
  deriving Inhabited

def index : V → Nat
  | .inl p => p.val
  | .inr p => 8+p.val

def atom (p : Nat) (x : V) : Nat := (p >>> (6 * index x)) % 64

def neighbours (p : Nat) (x : V) : Nat :=
  ∑ y : V, if adj x y then atom p y else 0

def valid (p : Point) : Prop :=
  (∑ x : V, atom p.left x) = 40 ∧ (∑ x : V, atom p.right x) = 40 ∧
  (∀ x : V, atom p.leftNeighbors x = neighbours p.left x) ∧
  (∀ x : V, atom p.rightNeighbors x = neighbours p.right x)

instance (p : Point) : Decidable (valid p) := by unfold valid; infer_instance

def dot (p q : Nat) : Nat := ∑ x : V, atom p x * atom q x

def compatible (p q : Point) : Prop :=
  2*(dot p.left q.leftNeighbors + dot p.right q.rightNeighbors) ≤ p.bound + q.bound

instance (p q : Point) : Decidable (compatible p q) := by unfold compatible; infer_instance

noncomputable def normalized (p : Nat) (x : V) : ℝ := (atom p x : ℝ)/80
noncomputable def capacity (p : Point) (x : V) : ℝ := normalized p.left x + normalized p.right x

private theorem mass (p : Nat) (hp : (∑ x : V, atom p x) = 40) :
    (∑ x : V, normalized p x) = 1/2 := by
  unfold normalized
  rw [← Finset.sum_div, ← Nat.cast_sum, hp]
  norm_num

private theorem cross (p q d : Nat) (hd : ∀ x : V, atom d x = neighbours q x) :
    edge adj (normalized p) (normalized q) = (dot p d : ℝ)/6400 := by
  have natSum : (∑ x : V, ∑ y : V, if adj x y then atom p x*atom q y else 0) = dot p d := by
    unfold dot
    apply Finset.sum_congr rfl
    intro x _
    rw [hd,neighbours,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : adj x y <;> simp [h]
  rw [← natSum]
  unfold edge
  push_cast
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : adj x y <;> simp [h,normalized] <;> push_cast <;> ring

theorem atlas_region {I : Type} [Fintype I] (pts : I → Point)
    (hv : ∀ i, valid (pts i)) (hc : ∀ i j, compatible (pts i) (pts j))
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : (∑ i, a i) = 1) :
    let w := mix a (fun i => capacity (pts i))
    ∃ (S : Finset V) (j : V), j ∉ S ∧ (∑ x ∈ S, w x) ≤ 1/2 ∧
      1/2 - (∑ x ∈ S, w x) ≤ w j ∧
      energy (choose w S j) + energy (fun x => w x-choose w S j x) ≤
        ∑ i, a i*((pts i).bound/6400 : ℝ) := by
  apply paired_simplex (fun i => normalized (pts i).left) (fun i => normalized (pts i).right)
    (fun i => ((pts i).bound : ℝ)/6400) a ha hn
  · intro i x
    unfold normalized
    positivity
  · intro i x
    unfold normalized
    positivity
  · exact fun i => mass _ (hv i).1
  · intro i j
    rw [cross _ _ _ (hv j).2.2.1, cross _ _ _ (hv j).2.2.2]
    have hnat := hc i j
    unfold compatible at hnat
    have hreal : (2 : ℝ)*((dot (pts i).left (pts j).leftNeighbors : ℝ) +
        (dot (pts i).right (pts j).rightNeighbors : ℝ)) ≤
        ((pts i).bound : ℝ) + ((pts j).bound : ℝ) := by exact_mod_cast hnat
    linarith

end W160Pentagon
