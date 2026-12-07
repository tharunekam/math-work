import DiameterIndependentHalf
import TwelveCappedReplacement

namespace Erdos132.TwelveCappedDeletion
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.DiameterIndependentHalf (nbr Upper)
open scoped Classical

private theorem row_insert {S : Finset Plane} {v p : Plane} {d : ℝ} (vS : v∉S) :
    (nbr (insert v S) d p).card=(nbr S d p).card+(if dist p v=d then 1 else 0) := by
  classical
  have no : v∉nbr S d p := fun h => vS (Finset.mem_filter.mp h).1
  by_cases h : dist p v=d
  · simp [nbr,Finset.filter_insert,h,vS]
  · simp [nbr,Finset.filter_insert,h]

/-- Two different extensions of a set of at least four sites cannot both
have a degree-two diameter graph at the same physical distance. -/
theorem two_regular_impossible {S : Finset Plane} {o u : Plane} {d : ℝ}
    (positive : 0<d) (enough : 4≤S.card) (ou : o≠u) (oS : o∉S) (uS : u∉S)
    (upperO : Upper (insert o S) d) (upperU : Upper (insert u S) d)
    (regO : ∀ p∈insert o S,(nbr (insert o S) d p).card=2)
    (regU : ∀ p∈insert u S,(nbr (insert u S) d p).card=2) : False := by
  classical
  have rO := regO o (Finset.mem_insert_self _ _)
  rw [row_insert oS] at rO
  have self : dist o o≠d := by simpa using positive.ne
  simp only [if_neg self,Nat.add_zero] at rO
  obtain ⟨s,t,st,row⟩ := Finset.card_eq_two.mp rO
  have neigh (x : Plane) : x∈nbr S d o ↔ x=s ∨ x=t := by simp [row]
  have hs := Finset.mem_filter.mp ((neigh s).mpr (Or.inl rfl))
  have ht := Finset.mem_filter.mp ((neigh t).mpr (Or.inr rfl))
  have equal (p : Plane) (hp : p∈S) : dist p o=d ↔ dist p u=d := by
    have a := regO p (Finset.mem_insert_of_mem hp)
    have b := regU p (Finset.mem_insert_of_mem hp)
    rw [row_insert oS] at a
    rw [row_insert uS] at b
    by_cases so : dist p o=d <;> by_cases su : dist p u=d <;> simp_all <;> omega
  have us : dist u s=d := (dist_comm _ _).trans ((equal s hs.1).mp ((dist_comm _ _).trans hs.2))
  have ut : dist u t=d := (dist_comm _ _).trans ((equal t ht.1).mp ((dist_comm _ _).trans ht.2))
  let T := (S.erase s).erase t
  have tin : t∈S.erase s := Finset.mem_erase.mpr ⟨st.symm,ht.1⟩
  have sz1 := Finset.card_erase_add_one hs.1
  have sz2 := Finset.card_erase_add_one tin
  have large : 1<T.card := by change 1<((S.erase s).erase t).card; omega
  have key {v : Plane} (vT : v∈T) : v∈S ∧ v≠s ∧ v≠t := by
    obtain ⟨vt,rest⟩ := Finset.mem_erase.mp vT
    obtain ⟨vs,hv⟩ := Finset.mem_erase.mp rest
    exact ⟨hv,vs,vt⟩
  have noShared {v w : Plane} (vT : v∈T) (wT : w∈T) : dist v w≠d := by
    intro vw
    have V := key vT
    have W := key wT
    exact no_shared_edge ou st hs.1 ht.1 V.1 W.1 oS uS V.2.1.symm W.2.1.symm
      V.2.2.symm W.2.2.symm hs.2 ht.2 us ut vw upperO upperU
  have allAtS {v : Plane} (vT : v∈T) : dist s v=d := by
    have V := key vT
    have inc : nbr (insert o S) d v⊆{s,t} := by
      intro w hw
      obtain ⟨win,edge⟩ := Finset.mem_filter.mp hw
      rcases Finset.mem_insert.mp win with rfl|wS
      · have hit : v∈nbr S d o := Finset.mem_filter.mpr ⟨V.1,(dist_comm _ _).trans edge⟩
        exact False.elim (((neigh v).mp hit).elim V.2.1 V.2.2)
      · by_contra outside
        have nst : w≠s ∧ w≠t := by simpa using outside
        have wT : w∈T := Finset.mem_erase.mpr ⟨nst.2,Finset.mem_erase.mpr ⟨nst.1,wS⟩⟩
        exact noShared vT wT edge
    have eq : nbr (insert o S) d v={s,t} := by
      apply Finset.eq_of_subset_of_card_le inc
      rw [regO _ (Finset.mem_insert_of_mem V.1)]
      simp [st]
    have hit : s∈nbr (insert o S) d v := eq.symm ▸ Finset.mem_insert_self _ _
    exact (dist_comm _ _).trans (Finset.mem_filter.mp hit).2
  obtain ⟨v,vT,w,wT,vw⟩ := Finset.one_lt_card.mp large
  have ov : o≠v := fun e => oS (e.symm ▸ (key vT).1)
  have ow : o≠w := fun e => oS (e.symm ▸ (key wT).1)
  have inc : ({o,v,w} : Finset Plane)⊆nbr (insert o S) d s := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,(dist_comm _ _).trans hs.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (key vT).1,allAtS vT⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (key wT).1,allAtS wT⟩
  have impossible := Finset.card_le_card inc
  rw [regO _ (Finset.mem_insert_of_mem hs.1)] at impossible
  simp [ov,ow,vw] at impossible

end Erdos132.TwelveCappedDeletion
#print axioms Erdos132.TwelveCappedDeletion.two_regular_impossible
