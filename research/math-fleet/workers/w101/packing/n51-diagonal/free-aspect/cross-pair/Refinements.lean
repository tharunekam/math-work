import CrossSquares

namespace W101.CrossSquares
open OMA.S_mo_314229

/-- Replace one tile by any dissection of its exact oriented frame. -/
def RectPacking.refine {A B : Finset ℕ} {w h k : ℕ} (p : RectPacking A w h)
    (hk : k ∈ A) (q : RectPacking B (wd k (p.rot k)) (ht k (p.rot k)))
    (dis : Disjoint (A.erase k) B) : RectPacking ((A.erase k) ∪ B) w h := by
  let x := fun i => if i ∈ A.erase k then p.x i else p.x k + q.x i
  let y := fun i => if i ∈ A.erase k then p.y i else p.y k + q.y i
  let rot := fun i => if i ∈ A.erase k then p.rot i else q.rot i
  have outside {i : ℕ} (hi : i ∈ B) : i ∉ A.erase k :=
    fun h => Finset.disjoint_left.mp dis h hi
  have frame := p.fit k hk
  refine ⟨x, y, rot, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with ha | hb
    · simpa only [x, y, rot, if_pos ha] using p.fit i (Finset.mem_erase.mp ha).2
    · simp only [x, y, rot, if_neg (outside hb)]
      obtain ⟨hx, hy⟩ := q.fit i hb
      constructor <;> omega
  · intro i hi j hj ne
    rcases Finset.mem_union.mp hi with ha | hb
    · rcases Finset.mem_union.mp hj with ja | jb
      · simpa only [x, y, rot, if_pos ha, if_pos ja] using
          p.sep i (Finset.mem_erase.mp ha).2 j (Finset.mem_erase.mp ja).2 ne
      · simp only [x, y, rot, if_pos ha, if_neg (outside jb)]
        obtain ⟨jx, jy⟩ := q.fit j jb
        rcases p.sep i (Finset.mem_erase.mp ha).2 k hk (Finset.mem_erase.mp ha).1 with h|h|h|h
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
    · rcases Finset.mem_union.mp hj with ja | jb
      · simp only [x, y, rot, if_neg (outside hb), if_pos ja]
        obtain ⟨ix, iy⟩ := q.fit i hb
        rcases p.sep k hk j (Finset.mem_erase.mp ja).2 (Ne.symm (Finset.mem_erase.mp ja).1) with h|h|h|h
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
      · simp only [x, y, rot, if_neg (outside hb), if_neg (outside jb)]
        rcases q.sep i hb j jb ne with h|h|h|h
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
  · have tile : wd k (p.rot k) * ht k (p.rot k) = k * (k+1) := by
      cases p.rot k <;> simp [wd, ht, Nat.mul_comm]
    rw [Finset.sum_union dis, q.area, tile, Finset.sum_erase_add _ _ hk, p.area]

theorem RectPacking.tiles {A : Finset ℕ} {s : ℕ} (p : RectPacking A s s) (hs : 0 < s) :
    Tiles A :=
  Oblongs314229.tiles_of_packing hs _ p.x p.y p.rot p.fit p.sep p.area

/-- The two horizontal strips may have independent vertical cuts. -/
theorem staggered_tiles {A B C D : Finset ℕ} {a b c d h t : ℕ}
    (p : RectPacking A a h) (q : RectPacking B b h)
    (r : RectPacking C c t) (u : RectPacking D d t)
    (lower : Disjoint A B) (upper : Disjoint C D) (sep : Disjoint (A ∪ B) (C ∪ D))
    (width : c+d = a+b) (square : h+t = a+b) (hs : 0 < a+b) :
    Tiles ((A ∪ B) ∪ (C ∪ D)) := by
  have top : RectPacking (C ∪ D) (a+b) t := width ▸ beside r u upper
  let rectangle := stack (beside p q lower) top sep
  have board : RectPacking ((A ∪ B) ∪ (C ∪ D)) (a+b) (a+b) :=
    by simpa only [square] using rectangle
  exact board.tiles hs

end W101.CrossSquares
