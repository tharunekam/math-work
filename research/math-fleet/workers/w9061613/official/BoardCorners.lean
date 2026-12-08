import ConstrainedCases

namespace PentominoHoleExclusions

def cornerPoint (n : ℕ) (s t : Bool) (i : Fin 81) : ℕ × ℕ :=
  (if s then n-1-i.val/9 else i.val/9, if t then n-1-i.val%9 else i.val%9)

theorem cornerPoint_injective {n : ℕ} (hn : 9 ≤ n) (s t : Bool) :
    Function.Injective (cornerPoint n s t) := by
  intro i j hij
  have hx := congrArg Prod.fst hij
  have hy := congrArg Prod.snd hij
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  cases s <;> cases t <;> simp [cornerPoint] at hx hy <;> omega

def actualCorner (n : ℕ) (holes : Finset (ℕ × ℕ)) (s t : Bool) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter (fun i : Fin 81 => cornerPoint n s t i ∈ holes)).image (cornerPoint n s t)

theorem actualCorner_card {n : ℕ} (hn : 9 ≤ n) (holes : Finset (ℕ × ℕ)) (s t : Bool) :
    (actualCorner n holes s t).card = cornerCount n holes s t := by
  classical
  unfold actualCorner cornerCount
  rw [Finset.card_image_of_injective _ (cornerPoint_injective hn s t)]
  rfl

theorem actualCorner_subset (n : ℕ) (holes : Finset (ℕ × ℕ)) (s t : Bool) :
    actualCorner n holes s t ⊆ holes := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact (Finset.mem_filter.mp hi).2

theorem different_corners_disjoint {n : ℕ} (hn : 18 ≤ n) (holes : Finset (ℕ × ℕ))
    (s t u v : Bool) (different : (s,t) ≠ (u,v)) :
    Disjoint (actualCorner n holes s t) (actualCorner n holes u v) := by
  apply Finset.disjoint_left.mpr
  intro p hleft hright
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hleft
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hright
  have eq := hi.trans hj.symm
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  have hib := i.isLt
  have hjb := j.isLt
  cases s <;> cases t <;> cases u <;> cases v <;> simp_all [cornerPoint] <;> omega

end PentominoHoleExclusions

#print axioms PentominoHoleExclusions.cornerPoint_injective
#print axioms PentominoHoleExclusions.actualCorner_card
#print axioms PentominoHoleExclusions.different_corners_disjoint
