import BinaryMatchingPairs
import ThreeSpokeBinaryCell
import ThreeSpokeCross

namespace Erdos132.BinaryMatching
open Finset Erdos132.PlanarGram
open Erdos132.ThreeSpokeBatch
open scoped Classical

set_option maxHeartbeats 0 in
private theorem all_two : ∀f : Fin 4→Fin 4,8≤(∑i,(f i).val)→(∀i,(f i).val≠3)→∀i,(f i).val=2 := by decide

private theorem two_positive (P : Finset ℝ) (small : P.card≤2) (pos : ∀x∈P,0<x) :
    ∃l h : ℝ,0<l ∧ l<h ∧ ∀x∈P,x=l ∨ x=h := by
  classical
  let B : Finset ℝ := {1,2}
  have cb : B.card=2 := by norm_num [B]
  have cap : 2≤(P∪B).card := cb.symm.trans_le (card_le_card subset_union_right)
  obtain ⟨T,pt,sub,count⟩ := exists_subsuperset_card_eq (subset_union_left : P⊆P∪B) small cap
  let e := T.orderEmbOfFin count
  have sites (i : Fin 2) : e i∈T := by
    have hit : e i∈Set.range e := ⟨i,rfl⟩
    rwa [show Set.range e=(↑T:Set ℝ) from T.range_orderEmbOfFin count] at hit
  have positive := sub (sites 0)
  have lp : 0<e 0 := by
    rcases mem_union.mp positive with h|h
    · exact pos _ h
    · simp only [B,mem_insert,mem_singleton] at h
      rcases h with h|h <;> rw [h] <;> norm_num
  refine ⟨e 0,e 1,lp,e.strictMono (by decide),?_⟩
  intro x hx
  have hit : x∈Set.range e := by
    rw [show Set.range e=(↑T:Set ℝ) from T.range_orderEmbOfFin count]
    exact pt hx
  obtain ⟨i,rfl⟩ := hit
  fin_cases i <;> simp

/-- Eight is the sharp threshold for requiring at least three cross lengths
under the two-internal-level four-child hypotheses. -/
theorem three_cross_of_eight (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (many : 8≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3) :
    3≤(crossLengths S g).card := by
  classical
  let F (k : Fin 4) := S.filter (fun x=>g x=k)
  by_cases full : ∃k,(F k).card=3
  · obtain ⟨k,h⟩ := full
    exact BinarySpokes.three_cross_with_child S g pc many k h inside
  let n (k : Fin 4) : Fin 4 := ⟨(F k).card,Nat.lt_succ_of_le (small k)⟩
  have total : S.card=∑i,(n i).val := card_eq_sum_card_fiberwise (fun x _=>mem_univ (g x))
  have two (k : Fin 4) : (F k).card=2 := all_two n (many.trans_eq total) (fun i h=>full ⟨i,h⟩) k
  let E (k : Fin 4) : F k≃Fin 2 := (F k).equivFinOfCardEq (two k)
  let p := fun k=>((E k).symm 0).val
  let z := fun k=>((E k).symm 1).val
  have pm (i : Fin 4) : p i∈S ∧ g (p i)=i := mem_filter.mp ((E i).symm 0).property
  have zm (i : Fin 4) : z i∈S ∧ g (z i)=i := mem_filter.mp ((E i).symm 1).property
  have distinct (i j : Fin 4) : z i≠p j := by
    intro e
    obtain rfl : i=j := ((zm i).2.symm.trans (congrArg g e)).trans (pm j).2
    have sub : (E i).symm 1=(E i).symm 0 := Subtype.ext e
    exact (by decide : (1:Fin 2)≠0) ((E i).symm.injective sub)
  by_contra! lo
  have pos (d : ℝ) (h : d∈crossLengths S g) : 0<d := by
    obtain ⟨e,mem,rfl⟩ := mem_image.mp h
    exact dist_pos.mpr (mem_offDiag.mp (mem_filter.mp mem).1).2.2
  obtain ⟨L,H,lp,lh,values⟩ := two_positive (crossLengths S g) (by omega) pos
  let K := L⁻¹
  let t := (H/L)^2
  have kp : 0<K := inv_pos.mpr lp
  have high : 1<H/L := (lt_div_iff₀ lp).mpr (by simpa using lh)
  have tp : 1<t := by dsimp [t]; nlinarith [sq_nonneg (H/L-1)]
  have unitScale (x y : Plane) (hx : x∈S) (hy : y∈S) (ne : g x≠g y) :
      sqDist (K • x) (K • y)=1 ∨ sqDist (K • x) (K • y)=t := by
    have hit : dist x y∈crossLengths S g := mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hx,hy,fun e=>ne (congrArg g e)⟩,ne⟩,rfl⟩
    rw [ThreeSpokeCells.scaled,sqDist]
    rcases values _ hit with a|b
    · left; rw [a]; dsimp [K]; field_simp [lp.ne']
    · right; rw [b]; dsimp [K,t]; ring
  have neq {x y : Plane} (ix iy : Fin 4) (px : g x=ix) (py : g y=iy) (ne : ix≠iy) : g x≠g y :=
    fun e=>ne ((px.symm.trans e).trans py)
  have internalLevel (i : Fin 4) := inside (z i) (zm i).1 (p i) (pm i).1 (distinct i i) ((zm i).2.trans (pm i).2.symm)
  have scinj : Function.Injective (fun x : Plane=>K • x) := by
    intro x y e
    have h := congrArg (fun z : Plane=>K⁻¹ • z) e
    simpa [smul_smul,kp.ne'] using h
  refine no_four_pairs (fun i=>K • p i) (fun i=>K • z i) t tp
    (fun i j ne=>unitScale _ _ (pm i).1 (pm j).1 (neq i j (pm i).2 (pm j).2 ne))
    (fun i j ne=>unitScale _ _ (zm i).1 (pm j).1 (neq i j (zm i).2 (pm j).2 ne))
    (fun i j ne=>unitScale _ _ (zm i).1 (zm j).1 (neq i j (zm i).2 (zm j).2 ne))
    (fun i j e=>distinct i j (scinj e)) ?_
  intro i j
  have nzc : c^2≠0 := pow_ne_zero _ pc.ne'
  simp only [ThreeSpokeCells.scaled]
  rcases internalLevel i with A|A <;> rcases internalLevel j with B|B
  · exact Or.inl (congrArg _ (mul_left_cancel₀ nzc (A.trans B.symm)))
  · right; left
    have e : 3*sqDist (z i) (p i)=sqDist (z j) (p j) := by
      apply mul_left_cancel₀ nzc
      linear_combination 3*A-B
    rw [←e]; ring
  · right; right
    have e : sqDist (z i) (p i)=3*sqDist (z j) (p j) := by
      apply mul_left_cancel₀ nzc
      linear_combination A-3*B
    rw [e]; ring
  · exact Or.inl (congrArg _ (mul_left_cancel₀ nzc (A.trans B.symm)))

#print axioms three_cross_of_eight
end Erdos132.BinaryMatching
