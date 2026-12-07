/-! A square of side 2h can be tiled using two disjoint side-h
tilings and the oblongs h-1 and h, provided both are available.
Compile after the registered mo-314229.R1.H1 packing theorem. -/

namespace W101Shelf
open OMA.S_mo_314229

structure Packing (A : Finset ℕ) (w h : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  r : ℕ → Bool
  bounds : ∀ k ∈ A, x k + wd k (r k) ≤ w ∧ y k + ht k (r k) ≤ h
  sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
    x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
    y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k
  area : (∑ k ∈ A, k * (k+1)) = w * h

private theorem width_flip (k : ℕ) (b : Bool) : wd k (!b) = ht k b := by cases b <;> rfl
private theorem height_flip (k : ℕ) (b : Bool) : ht k (!b) = wd k b := by cases b <;> rfl

def Packing.transpose {A : Finset ℕ} {w h : ℕ} (p : Packing A w h) : Packing A h w where
  x := p.y
  y := p.x
  r := fun k => !(p.r k)
  bounds := by
    intro k hk
    simpa only [width_flip, height_flip] using (p.bounds k hk).symm
  sep := by
    intro k hk l hl hne
    have separated := p.sep k hk l hl hne
    simp only [width_flip, height_flip]
    tauto
  area := by simpa only [Nat.mul_comm h w] using p.area

def Packing.beside {A B : Finset ℕ} {w v h : ℕ}
    (p : Packing A w h) (q : Packing B v h) (disj : Disjoint A B) :
    Packing (A ∪ B) (w+v) h := by
  let x := fun k => if k ∈ A then p.x k else w + q.x k
  let y := fun k => if k ∈ A then p.y k else q.y k
  let r := fun k => if k ∈ A then p.r k else q.r k
  refine ⟨x, y, r, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_union.mp hk with ka | kb
    · obtain ⟨hx, hy⟩ := p.bounds k ka
      simp only [x, y, r, if_pos ka]
      exact ⟨by omega, hy⟩
    · have ka : k ∉ A := fun hka => Finset.disjoint_left.mp disj hka kb
      obtain ⟨hx, hy⟩ := q.bounds k kb
      simp only [x, y, r, if_neg ka]
      exact ⟨by omega, hy⟩
  · intro k hk l hl ne
    by_cases ka : k ∈ A
    · by_cases la : l ∈ A
      · simpa only [x, y, r, if_pos ka, if_pos la] using p.sep k ka l la ne
      · simp only [x, y, r, if_pos ka, if_neg la]
        have bound := (p.bounds k ka).1
        exact Or.inl (by omega)
    · have kb := (Finset.mem_union.mp hk).resolve_left ka
      by_cases la : l ∈ A
      · simp only [x, y, r, if_neg ka, if_pos la]
        have bound := (p.bounds l la).1
        exact Or.inr (Or.inl (by omega))
      · have lb := (Finset.mem_union.mp hl).resolve_left la
        simpa only [x, y, r, if_neg ka, if_neg la, Nat.add_assoc, Nat.add_le_add_iff_left] using
          q.sep k kb l lb ne
  · rw [Finset.sum_union disj, p.area, q.area, Nat.add_mul]

def Packing.above {A B : Finset ℕ} {w h g : ℕ} (p : Packing A w h) (q : Packing B w g)
    (disj : Disjoint A B) : Packing (A ∪ B) w (h+g) :=
  (p.transpose.beside q.transpose disj).transpose

def Packing.bare (k : ℕ) : Packing {k} k (k+1) where
  x := fun _ => 0
  y := fun _ => 0
  r := fun _ => true
  bounds := by
    intro j hj
    rcases Finset.mem_singleton.mp hj with rfl
    simp [wd, ht]
  sep := by
    intro i hi j hj hne
    exact (hne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
  area := by simp

theorem two_square_shelf {A B : Finset ℕ} (t : ℕ)
    (p : Packing A (t+1) (t+1)) (q : Packing B (t+1) (t+1))
    (ab : Disjoint A B) (fresh : Disjoint (A ∪ B) ({t} ∪ {t+1} : Finset ℕ)) :
    Tiles ((A ∪ B) ∪ ({t} ∪ {t+1} : Finset ℕ)) := by
  have distinct : Disjoint ({t} : Finset ℕ) {t+1} := by simp
  have width : t + (t+1+1) = (t+1)+(t+1) := by omega
  let band : Packing ({t} ∪ {t+1}) ((t+1)+(t+1)) (t+1) := by
    simpa only [width] using (Packing.bare t).beside (Packing.bare (t+1)).transpose distinct
  let board := (p.beside q ab).above band fresh
  exact Oblongs314229.tiles_of_packing (by omega) _ board.x board.y board.r board.bounds board.sep board.area

#print axioms two_square_shelf
end W101Shelf
