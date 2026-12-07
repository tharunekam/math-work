import TorsionBankSymmetries

namespace Erdos132.TorsionWaste

open OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes TorsionOldBanks TorsionBankSymmetries
open scoped ComplexConjugate Classical BigOperators

theorem conj_ne {v : ℂ} (vn : v≠0) : conj v≠0 :=
  fun e => vn ((starRingEnd ℂ).injective (e.trans (map_zero _).symm))

theorem eight {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Nat.Coprime 2 q)
    (three : 2<q) {p v : ℂ} (pn : p≠0) (vn : v≠0) : (bad q p v).card≤8 := by
  classical
  by_cases both : ‖p‖=1 ∧ ‖v‖=1
  · simp [bad,both]
  · have nu : ‖p‖≠1 ∨ ‖v‖≠1 := by tauto
    have nu' : ‖p‖≠1 ∨ ‖conj v‖≠1 := by simpa only [Complex.norm_conj] using nu
    rw [bad,if_neg both]
    have l := four hz odd three pn vn nu
    have r := four hz odd three pn (conj_ne vn) nu'
    exact (Finset.card_union_le _ _).trans (by omega)

theorem five {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {p : ℂ} (pn : p≠0) : (bad q p p).card≤5 := by
  classical
  by_cases u : ‖p‖=1
  · simp [bad,u]
  · rw [bad,if_neg (fun h => u h.1)]
    have l := same_coset hz odd pn u
    have r := four hz cop three pn (conj_ne pn) (Or.inl u)
    exact (Finset.card_union_le _ _).trans (by omega)

theorem four_base {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Nat.Coprime 2 q)
    (three : 2<q) {b p : ℂ} (bg : b∈grid q) (pn : p≠0) : (bad q p b).card≤4 := by
  classical
  have pos : 0<q := by omega
  have bu := unit_of_root pos.ne' ((mem_grid pos).mp bg)
  by_cases u : ‖p‖=1
  · simp [bad,u,bu]
  · have same : exceptional q p b=exceptional q p (conj b) := by
      simp only [exceptional,grid_offsets pos p bg,grid_offsets pos p (root_conj pos bg)]
    rw [bad,if_neg (fun h => u h.1),←same,Finset.union_self]
    exact four hz odd three pn (nonzero_of_unit bu) (Or.inl u)

noncomputable def losses {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : α→α→Finset β) (G : Finset α) := G.biUnion (fun x => G.biUnion (H x))

theorem count {α β : Type*} [DecidableEq α] [DecidableEq β] (H : α→α→Finset β)
    (flip : ∀x y,H x y=H y x) (b : α) (U : Finset α) (base : H b b=∅)
    (diagonal : ∀p∈U,(H p p).card≤5) (marked : ∀p∈U,(H p b).card≤4)
    (other : ∀p∈U,∀v∈U,(H p v).card≤8) :
    (losses H (insert b U)).card≤U.card*(4*U.card+5) := by
  classical
  have all (T : Finset α) (sub : T⊆U) :
      (losses H (insert b T)).card≤T.card*(4*T.card+5) := by
    induction T using Finset.induction_on with
    | empty => simp [losses,base]
    | @insert p T fresh ih =>
      have pu : p∈U := sub (Finset.mem_insert_self _ _)
      have tu : T⊆U := fun _ ht => sub (Finset.mem_insert_of_mem ht)
      let L := losses H (insert b T)
      let F := T.biUnion (H p)
      have cut : H p p ∪ H p b ∪ F ∪ L ⊇ losses H (insert b (insert p T)) := by
        intro d hd
        obtain ⟨x,hx,inner⟩ := Finset.mem_biUnion.mp hd
        obtain ⟨y,hy,mem⟩ := Finset.mem_biUnion.mp inner
        have split {z : α} (h : z∈insert b (insert p T)) : z=p ∨ z∈insert b T := by
          rcases Finset.mem_insert.mp h with e|h
          · exact Or.inr (Finset.mem_insert.mpr (Or.inl e))
          · rcases Finset.mem_insert.mp h with e|t
            · exact Or.inl e
            · exact Or.inr (Finset.mem_insert_of_mem t)
        have row {z : α} (h : z∈insert b T) (hit : d∈H p z) :
            d∈H p p ∪ H p b ∪ F ∪ L := by
          apply Finset.mem_union_left
          rcases Finset.mem_insert.mp h with rfl|t
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hit)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,t,hit⟩)
        rcases split hx with rfl|xx <;> rcases split hy with rfl|yy
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ mem))
        · exact row yy mem
        · exact row xx (by rwa [flip p x])
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,xx,Finset.mem_biUnion.mpr ⟨y,yy,mem⟩⟩)
      have sizeF : F.card≤8*T.card := calc
        _ ≤ ∑v∈T,(H p v).card := Finset.card_biUnion_le
        _ ≤ ∑_v∈T,(8:ℕ) := Finset.sum_le_sum (fun v hv => other p pu v (tu hv))
        _ = _ := by simp [Nat.mul_comm]
      have back : L.card≤T.card*(4*T.card+5) := ih tu
      have a := Finset.card_union_le (H p p) (H p b)
      have c := Finset.card_union_le (H p p∪H p b) F
      have e := Finset.card_union_le (H p p∪H p b∪F) L
      have l := Finset.card_le_card cut
      have ss := diagonal p pu
      have rr := marked p pu
      rw [Finset.card_insert_of_notMem fresh]
      nlinarith
  exact all U (fun _ h => h)

#print axioms eight
#print axioms five
#print axioms four_base
#print axioms count

end Erdos132.TorsionWaste