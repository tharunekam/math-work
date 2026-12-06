import OMARegistered.PriorH1

/-! Build a square from disjoint tiled rectangles with consecutive dimensions.
The remaining two quadrants are precisely the oblongs labelled u and v. -/
namespace W101.CrossSquares
open OMA.S_mo_314229

structure RectPacking (A : Finset ℕ) (w h : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  rot : ℕ → Bool
  fit : ∀ k ∈ A, x k + wd k (rot k) ≤ w ∧ y k + ht k (rot k) ≤ h
  sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
    x k + wd k (rot k) ≤ x l ∨ x l + wd l (rot l) ≤ x k ∨
    y k + ht k (rot k) ≤ y l ∨ y l + ht l (rot l) ≤ y k
  area : ∑ k ∈ A, k * (k+1) = w*h

private theorem wd_flip (k : ℕ) (b : Bool) : wd k (!b) = ht k b := by
  cases b <;> rfl

private theorem ht_flip (k : ℕ) (b : Bool) : ht k (!b) = wd k b := by
  cases b <;> rfl

def RectPacking.transpose {A : Finset ℕ} {w h : ℕ} (p : RectPacking A w h) :
    RectPacking A h w where
  x := p.y
  y := p.x
  rot := fun k => !(p.rot k)
  fit := by
    intro k hk
    simpa only [wd_flip, ht_flip] using And.intro (p.fit k hk).2 (p.fit k hk).1
  sep := by
    intro k hk l hl ne
    simp only [wd_flip, ht_flip]
    rcases p.sep k hk l hl ne with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  area := p.area.trans (Nat.mul_comm _ _)

def singleton (k : ℕ) (b : Bool) : RectPacking {k} (wd k b) (ht k b) where
  x := fun _ => 0
  y := fun _ => 0
  rot := fun _ => b
  fit := by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    simp
  sep := by
    intro i hi j hj ne
    exact (ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
  area := by cases b <;> simp [wd, ht, Nat.mul_comm]

def beside {A B : Finset ℕ} {w v h : ℕ} (p : RectPacking A w h)
    (q : RectPacking B v h) (dis : Disjoint A B) : RectPacking (A ∪ B) (w+v) h := by
  let x := fun k => if k ∈ A then p.x k else w + q.x k
  let y := fun k => if k ∈ A then p.y k else q.y k
  let r := fun k => if k ∈ A then p.rot k else q.rot k
  have outside {k : ℕ} (hb : k ∈ B) : k ∉ A := fun ha => Finset.disjoint_left.mp dis ha hb
  refine ⟨x,y,r,?_,?_,?_⟩
  · intro k hk
    rcases Finset.mem_union.mp hk with ha | hb
    · simp only [x,y,r,if_pos ha]
      obtain ⟨hx,hy⟩ := p.fit k ha
      exact ⟨by omega,hy⟩
    · simp only [x,y,r,if_neg (outside hb)]
      obtain ⟨hx,hy⟩ := q.fit k hb
      exact ⟨by omega,hy⟩
  · intro k hk l hl ne
    rcases Finset.mem_union.mp hk with ka | kb
    · rcases Finset.mem_union.mp hl with la | lb
      · simpa only [x,y,r,if_pos ka,if_pos la] using p.sep k ka l la ne
      · simp only [x,y,r,if_pos ka,if_neg (outside lb)]
        exact Or.inl (by have bound := (p.fit k ka).1; omega)
    · rcases Finset.mem_union.mp hl with la | lb
      · simp only [x,y,r,if_neg (outside kb),if_pos la]
        exact Or.inr (Or.inl (by have bound := (p.fit l la).1; omega))
      · simp only [x,y,r,if_neg (outside kb),if_neg (outside lb)]
        rcases q.sep k kb l lb ne with h | h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
  · rw [Finset.sum_union dis, p.area, q.area, Nat.add_mul]

def stack {A B : Finset ℕ} {w h v : ℕ} (p : RectPacking A w h)
    (q : RectPacking B w v) (dis : Disjoint A B) : RectPacking (A ∪ B) w (h+v) :=
  (beside p.transpose q.transpose dis).transpose

theorem cross_tiles {A B : Finset ℕ} {u v : ℕ}
    (p : RectPacking A u v) (q : RectPacking B (u+1) (v+1))
    (dis : Disjoint A B) (ua : u ∉ A) (ub : u ∉ B) (va : v ∉ A) (vb : v ∉ B)
    (ne : u ≠ v) : Tiles ((A ∪ {v}) ∪ ({u} ∪ B)) := by
  have topDis : Disjoint A {v} := Finset.disjoint_left.mpr (by
    intro k hk hv
    exact va ((Finset.mem_singleton.mp hv) ▸ hk))
  have bottomDis : Disjoint {u} B := Finset.disjoint_left.mpr (by
    intro k hu hk
    exact ub ((Finset.mem_singleton.mp hu) ▸ hk))
  have halves : Disjoint (A ∪ {v}) ({u} ∪ B) := Finset.disjoint_left.mpr (by
    intro k hk hb
    rcases Finset.mem_union.mp hk with ka | kv <;> rcases Finset.mem_union.mp hb with ku | kb
    · exact ua ((Finset.mem_singleton.mp ku) ▸ ka)
    · exact Finset.disjoint_left.mp dis ka kb
    · exact ne ((Finset.mem_singleton.mp ku).symm.trans (Finset.mem_singleton.mp kv))
    · exact vb ((Finset.mem_singleton.mp kv) ▸ kb))
  let top : RectPacking (A ∪ {v}) (u+(v+1)) v := beside p (singleton v false) topDis
  let bottom : RectPacking ({u} ∪ B) (u+(v+1)) (u+1) := beside (singleton u true) q.transpose bottomDis
  have equalSides : v+(u+1) = u+(v+1) := by omega
  let rectangle := stack top bottom halves
  let board : RectPacking ((A ∪ {v}) ∪ ({u} ∪ B)) (u+(v+1)) (u+(v+1)) :=
    by simpa only [equalSides] using rectangle
  exact Oblongs314229.tiles_of_packing (by omega) _ board.x board.y board.rot board.fit board.sep board.area

end W101.CrossSquares
