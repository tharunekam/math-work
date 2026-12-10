import TwinsCross

/-! # Complete extension of the paired-tree labels to both permutations -/
namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

theorem extend_labels {α : Type} [Fintype α] (f g : α → V)
    (agreement : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ p : Equiv.Perm V, ∀ a, p (f a) = g a := by
  classical
  have aux (S : Finset α) : ∃ p : Equiv.Perm V, ∀ a ∈ S, p (f a) = g a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Equiv.refl _, by simp⟩
    | @insert a S _ ih =>
      obtain ⟨p,hp⟩ := ih
      by_cases seen : ∃ b ∈ S, f a = f b
      · obtain ⟨b,hb,eq⟩ := seen
        refine ⟨p, ?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · rw [eq, hp b hb, (agreement _ _).mp eq]
        · exact hp i h
      · refine ⟨p.trans (Equiv.swap (p (f a)) (g a)), ?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · exact Equiv.swap_apply_left _ _
        · have left : p (f i) ≠ p (f a) :=
            fun he => seen ⟨i,h,(p.injective he).symm⟩
          have right : p (f i) ≠ g a := by
            rw [hp i h]
            exact fun he => seen ⟨i,h,(agreement _ _).mpr he.symm⟩
          exact (Equiv.swap_apply_of_ne_of_ne left right).trans (hp i h)
  obtain ⟨p,hp⟩ := aux univ
  exact ⟨p,fun a => hp a (mem_univ _)⟩

variable {R : Inc} {x z : V} {short : Bool}
  {t : Branches R x} {u : Branches (dual R) z}

structure Names (short : Bool) (t : Branches R x) (u : Branches (dual R) z)
    (p : Equiv.Perm V) : Prop where
  root : p 0 = x
  one : ∀ i : Fin 3, p (Fin.ofNat 35 (1 + i.val)) = u.a i
  two : ∀ j : Fin 6, p (Fin.ofNat 35 (4 + j.val)) = t.b j
  three : ∀ k : Fin 12, p (leaf short k) = u.c k

theorem name_side (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    (rem : ∀ i, short = false ∨ i ≠ 0 → distant R x (u.a i))
    (ov : short = true → t.b 0 = u.c 0) : ∃ p, Names short t u p := by
  obtain ⟨p,hp⟩ := extend_labels (label short) (value t u)
    (fun a b => (labels_agree short a b).trans (values_agree h e rem ov a b).symm)
  exact ⟨p, hp (.inl ()), fun i => hp (.inr (.inl i)),
    fun j => hp (.inr (.inr (.inl j))), fun k => hp (.inr (.inr (.inr k)))⟩

theorem edges_of_names {p q : Equiv.Perm V} (hp : Names short t u p)
    (hq : Names (R := dual R) short u t q) :
    (∀ i : Fin 3, R (p 0) (q (Fin.ofNat 35 (1 + i.val))) = true) ∧
    (∀ j : Fin 6, R (p (Fin.ofNat 35 (4 + j.val))) (q (Fin.ofNat 35 (1 + j.val / 2))) = true) ∧
    (∀ k : Fin 12, R (p (Fin.ofNat 35 (4 + k.val / 2))) (q (leaf short k)) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hp.root, hq.one i]
    exact t.first i
  · intro j
    change R (p (Fin.ofNat 35 (4+j.val))) (q (Fin.ofNat 35 (1+(up j).val))) = true
    rw [hp.two j, hq.one (up j)]
    exact t.second j
  · intro k
    change R (p (Fin.ofNat 35 (4+(down k).val))) (q (leaf short k)) = true
    rw [hp.two (down k), hq.three k]
    exact t.third k

theorem normalize_trees (h : ValidInc 35 R) (x z : V) (e : 2 ≤ pointCount R x z) :
    ∃ (p : Perms) (short : Bool), Trees short (renamed R p) := by
  obtain ⟨short, t, u, pair⟩ := choose_pair h x z e
  obtain ⟨p,hp⟩ := name_side h e pair.remoteX pair.overlapX
  have ed : 2 ≤ pointCount (dual R) z x := by rw [dual_count h]; exact e
  obtain ⟨q,hq⟩ := name_side (R := dual R) (t := u) (u := t) h.transpose ed
    pair.remoteZ pair.overlapZ
  let pp : Perms := fun s => if s then q else p
  have f := edges_of_names hp hq
  have g := edges_of_names (R := dual R) (t := u) (u := t) hq hp
  refine ⟨pp,short,?_,?_,?_,?_⟩
  · intro s i
    cases s
    · exact f.1 i
    · exact g.1 i
  · intro s j
    cases s
    · exact f.2.1 j
    · exact g.2.1 j
  · intro s k
    cases s
    · exact f.2.2 k
    · exact g.2.2 k
  · intro s i hi
    rw [renamed_distant]
    cases s
    · change distant R (p 0) (p (Fin.ofNat 35 (1 + i.val)))
      rw [hp.root, hp.one i]
      exact pair.remoteX i hi
    · change distant (dual R) (q 0) (q (Fin.ofNat 35 (1 + i.val)))
      rw [hq.root, hq.one i]
      exact pair.remoteZ i hi

end Cage70.Twins

#print axioms Cage70.Twins.extend_labels
#print axioms Cage70.Twins.name_side
#print axioms Cage70.Twins.normalize_trees
