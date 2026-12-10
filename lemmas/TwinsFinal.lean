import TwinsBuild
import TwinsBinary
import TwinsReorder
import TwinsAttach
import ClassifierTwins

/-! # Complete reduction from both distance graphs lacking a five-clique
to one of the 174 explicit paired-tree inputs
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

variable {b : Bool} {R : Inc} {M : Mat}

theorem Trees.flip (t : Trees b R) : Trees b (side R true) := by
  have eq (s : Bool) : side (side R true) s = side R (!s) := by cases s <;> rfl
  constructor
  · intro s i
    rw [eq]
    exact t.one _ _
  · intro s i
    rw [eq]
    exact t.two (!s) i
  · intro s i
    rw [eq]
    exact t.three _ _
  · intro s i hi
    rw [eq]
    exact t.remote _ _ hi

theorem rank_basic {p : Orders}
    (a : ∀ i j, M i j = cross b R false (p false i) (p true j)) :
    Ranked b R M p := by
  intro s i j
  cases s
  · exact a i j
  · exact (a j i).trans (cross_rev b R false _ _).symm

theorem select_matrix (h : ValidInc 35 R) (n : Avoid R) (t : Trees b R) :
    ∃ (U : Inc) (k : Fin 174) (p : Orders), ValidInc 35 U ∧ Avoid U ∧
      Trees b U ∧ b = decide (kind k = 10) ∧ (∀ s, Allowed b (p s)) ∧
      Ranked b U (mask (seed k)) p := by
  have rev (i j : I) : cross b R false i j = cross b R true j i :=
    (cross_rev b R false j i).symm
  have col (j : I) : degree (fun i => cross b R false i j) ≤ 2 := by
    simp only [rev]
    exact cross_degree h t true j
  have cs (i k j : I) (ne : i ≠ k) (eq : i.val / 2 = k.val / 2) :
      cross b R false i j = true → cross b R false k j = false := by
    rw [rev,rev k j]
    exact cross_siblings h t true _ _ _ ne eq
  have path (e : b = true) : (∀ j, cross b R false 0 j = false) ∧
      (∀ i, cross b R false i 0 = false) ∧ cross b R false 1 1 = false := by
    subst b
    exact cross_path h t false
  obtain ⟨k,p,q,flip,hk,hp,hq,m⟩ := classify_unbased b (M := cross b R false)
    (cross_degree h t false) col (cross_siblings h t false) cs path (cross_sum h t false)
  cases flip
  · refine ⟨R,k,(fun s => if s then q else p),h,n,t,hk,?_,?_⟩
    · intro s; cases s
      · exact hp
      · exact hq
    · exact rank_basic (fun i j => (m i j).symm)
  · refine ⟨side R true,k,(fun s => if s then p else q),h.transpose,n.flip true,t.flip,hk,?_,?_⟩
    · intro s; cases s
      · exact hq
      · exact hp
    · apply rank_basic
      intro i j
      exact (m i j).symm.trans (rev (p j) (q i))

theorem position_matrix (h : ValidInc 35 R) (n : Avoid R) (t : Trees b R)
    {p : Orders} (hp : ∀ s, Allowed b (p s)) (rank : Ranked b R M p) :
    ∃ U, ValidInc 35 U ∧ Avoid U ∧ Trees b U ∧ Positioned b U M := by
  have fixed (e : b = true) (s : Bool) := ((hp s).2 e).1
  obtain ⟨q,hq,hq0,aligned⟩ := rank.children h t fixed
  obtain ⟨r,tree,moves,_⟩ := reorder_trees t p q (fun s => sibling_iff _ (hp s).1)
    fixed (fun s i => congrArg Fin.val (hq s i)) hq0
  exact ⟨renamed R r,h.perm _ _,n.move r,tree,positioned_of rank fixed hq aligned r moves⟩

theorem place_all (h : ValidInc 35 R) (n : Avoid R) (t : Trees b R)
    (al : Positioned b R M) :
    ∃ U, ValidInc 35 U ∧ Avoid U ∧ Fits U (build b M) := by
  have cap (s : Bool) (i : Fin 12) :
      (allot b M s i).card ≤ (univ.filter fun x => Down b R s i x ∧ fresh b x).card := by
    exact card_image_le.trans ((card_range _).le.trans (amount_le h t al s i))
  obtain ⟨r,fix,mapped⟩ := attach h t (allot b M) (allot_fresh h t al)
    (allot_disjoint h t al) cap
  have pos : Positioned b (renamed R r) M := fun s i j =>
    (meet_fix r fix).trans (al s i j)
  exact ⟨renamed R r,h.perm _ _,n.move r,fits_build (t.fix r fix) pos
    (fun s i x a => (down_fix r fix).mpr (mapped s i x a))⟩

theorem has_start (h : ValidInc 35 R) (a : Avoid R) :
    ∃ (T : Inc) (k : Fin 174), ValidInc 35 T ∧ Avoid T ∧
      Fits T (build (decide (kind k = 10)) (mask (seed k))) := by
  obtain ⟨s,x,z,e⟩ := a.pair h
  have hS := side_valid h s
  obtain ⟨p,b,t⟩ := normalize_trees hS x z e
  obtain ⟨U,k,q,hU,nU,tU,hk,allowed,rank⟩ := select_matrix
    (R := renamed (side R s) p) (hS.perm _ _) ((a.flip s).move p) t
  obtain ⟨W,hW,nW,tW,pos⟩ := position_matrix hU nU tU allowed rank
  obtain ⟨T,hT,nT,fit⟩ := place_all hW nW tW pos
  rw [hk] at fit
  exact ⟨T,k,hT,nT,fit⟩

end Cage70.Twins
#print axioms Cage70.Twins.select_matrix
#print axioms Cage70.Twins.has_start
