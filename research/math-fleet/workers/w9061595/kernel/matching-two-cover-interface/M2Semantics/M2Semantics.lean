import IntersectCompletion
import M2Vertex
import Mathlib.Data.List.Sort

namespace E19MatchTwo
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.CodeBridge

/-- The hereditary family contains no three pairwise disjoint triples. -/
def noThree (P : Finset Block) : Prop :=
  ¬ ∃ A ∈ P, ∃ B ∈ P, ∃ C ∈ P, A ∩ B = ∅ ∧ A ∩ C = ∅ ∧ B ∩ C = ∅

theorem noThree_mono {P Q : Finset Block} (sub : P ⊆ Q) (h : noThree Q) : noThree P := by
  rintro ⟨A,a,B,b,C,c,ab,ac,bc⟩
  exact h ⟨A,sub a,B,sub b,C,sub c,ab,ac,bc⟩

private theorem empty_back (p : Point ≃ Point) {A B : Block}
    (empty : rename p A ∩ rename p B = ∅) : A ∩ B = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨v,hv⟩
  have h : p v ∈ rename p A ∩ rename p B := Finset.mem_inter.mpr
    ⟨(mem_rename p A v).mpr (Finset.mem_inter.mp hv).1,
     (mem_rename p B v).mpr (Finset.mem_inter.mp hv).2⟩
  simpa only [empty, Finset.notMem_empty] using h

theorem noThree_relabel (p : Point ≃ Point) (P : Finset Block) (h : noThree P) :
    noThree (relabel p P) := by
  rintro ⟨A,hA,B,hB,C,hC,ab,ac,bc⟩
  obtain ⟨A0,a,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B0,b,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨C0,c,rfl⟩ := Finset.mem_image.mp hC
  exact h ⟨A0,a,B0,b,C0,c,empty_back p ab,empty_back p ac,empty_back p bc⟩

private theorem member_bit {i : Nat} (hi : i < 165) {v : Point} (h : v ∈ decodeBlock i) :
    (vmask i).testBit v.val = true := by
  rcases e : rawDecode i with ⟨a,b,c⟩
  have decoded : fastDecode i = (a,b,c) := (rawDecode_eq i).symm.trans e
  have marks := marked_at i hi
  simp only [marked, e, Bool.and_eq_true] at marks
  simp only [decodeBlock, decoded, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact marks.1.1
  · exact marks.1.2
  · exact marks.2

theorem disjoint_of_apart {a b : Nat} (ha : a < 165) (hb : b < 165)
    (ap : apart a b = true) : decodeBlock a ∩ decodeBlock b = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨v,hv⟩
  have zero : vmask a &&& vmask b = 0 := beq_iff_eq.mp ap
  have conflict := congrArg (fun n : Nat => n.testBit v.val) zero
  have impossible : true = false := by
    simpa only [Nat.testBit_and, member_bit ha (Finset.mem_inter.mp hv).1,
    member_bit hb (Finset.mem_inter.mp hv).2, Bool.true_and, Nat.zero_testBit] using conflict
  exact Bool.noConfusion impossible

private theorem oldMember {s : State} {i b : Nat} (h : s[i]? = some b) :
    decodeBlock b ∈ decodeState s :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,List.mem_of_getElem? h,rfl⟩)

theorem no_obstruction {s : State} {t i j : Nat} (bounds : ∀ a ∈ s, a < 165) (ht : t < 165)
    (good : noThree (insert (decodeBlock t) (decodeState s))) :
    obstruction s t i j ≠ true := by
  intro bad
  cases sa : s[i]? with
  | none => simp [obstruction,sa] at bad
  | some a =>
    cases sb : s[j]? with
    | none => simp [obstruction,sa,sb] at bad
    | some b =>
      have facts : (apart t a = true ∧ apart t b = true) ∧ apart a b = true := by
        simpa only [obstruction,sa,sb,Bool.and_eq_true] using bad
      have ha := bounds a (List.mem_of_getElem? sa)
      have hb := bounds b (List.mem_of_getElem? sb)
      exact good ⟨decodeBlock t,Finset.mem_insert_self _ _,decodeBlock a,
        Finset.mem_insert_of_mem (oldMember sa),decodeBlock b,
        Finset.mem_insert_of_mem (oldMember sb),disjoint_of_apart ht ha facts.1.1,
        disjoint_of_apart ht hb facts.1.2,disjoint_of_apart ha hb facts.2⟩

private theorem insert_agrees (a : Nat) (xs : List Nat) :
    insertNat a xs = List.orderedInsert (fun x y : Nat => x ≤ y) a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [insertNat,List.orderedInsert_cons,ih]

private theorem sort_agrees (xs : List Nat) : sorted xs = xs.mergeSort := by
  rw [List.mergeSort_eq_insertionSort (fun x y : Nat => x ≤ y)]
  have same : insertNat = List.orderedInsert (fun x y : Nat => x ≤ y) :=
    funext (fun a => funext (insert_agrees a))
  change xs.foldr insertNat [] = xs.foldr _ []
  rw [same]

theorem semanticImage {next : Array State} {s : State} {t w : Nat}
    (bounds : ∀ a ∈ s, a < 165) (ht : t < 165)
    (good : noThree (insert (decodeBlock t) (decodeState s)))
    (ok : accept next s t w = true) :
    ∃ (p : List Nat) (j : Nat), permutationOK p = true ∧
      next[j]? = some (orderedImage p (t::s)) := by
  by_cases odd : w%2 == 1
  · have bad : obstruction s t (w/2%16) (w/32%16) = true := by
      simpa only [accept, if_pos odd] using ok
    exact False.elim (no_obstruction bounds ht good bad)
  · have raw : literal next s t w = true := by simpa only [accept, if_neg odd] using ok
    have terms : permutationOK (pointPerm w) = true ∧ next[targetRow w]? =
        some (sorted ((t::s).map (rawImage (pointPerm w)))) := by
      simpa only [literal, Bool.and_eq_true, beq_iff_eq] using raw
    have fe : rawImage (pointPerm w) = imageId (pointPerm w) := funext (rawImage_eq _)
    refine ⟨pointPerm w,targetRow w,terms.1,?_⟩
    simpa only [sort_agrees, fe, orderedImage] using terms.2

#print axioms semanticImage
end E19MatchTwo
