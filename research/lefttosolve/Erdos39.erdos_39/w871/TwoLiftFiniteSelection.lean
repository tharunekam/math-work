prelude
import ArcOriginFrequency
import TwoLiftEdgeBudget

namespace Erdos39.TwoLiftFiniteSelection

open Erdos39.ArcOriginSelection
open Erdos39.TwoLiftGap
open Erdos39.TwoLiftEdge

private theorem range_mem {i N : Nat} : i ∈ originList N ↔ i < N := by
  induction N with
  | zero => simp [originList]
  | succ N ih =>
    simp only [originList, List.mem_cons, ih]
    omega

private theorem range_nodup (N : Nat) : (originList N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih => exact List.nodup_cons.mpr ⟨fun hm => (Nat.lt_irrefl _ (range_mem.mp hm)), ih⟩

def physical (p : Nat) (free : List Nat) := free ++ free.map (p+·)

private theorem physical_ok (p : Nat) (free : List Nat) (nd : free.Nodup)
    (h : ∀ a ∈ free, a < p) :
    (physical p free).Nodup ∧ (physical p free).length=2*free.length ∧
      ∀ i ∈ physical p free, i<2*p := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨nd, List.Pairwise.map _ (fun a b hab he => hab (Nat.add_left_cancel he)) nd, ?_⟩
    intro a ha b hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
    have := h a ha
    omega
  · constructor
    · simp [physical, Nat.two_mul]
    · intro i hi
      rcases List.mem_append.mp hi with h0 | h1
      · have := h i h0; omega
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
        have := h z hz
        omega

private def value (i : Nat) := 4*(i*i)+i

private theorem accepts_iff {p w u i : Nat} (_hp : 0<p) (hu : u<2*p) :
    accepts (2*p) (value i%(2*p)) w u = true ↔ low p u i < w := by
  let q := 2*p
  let s := value i%q
  have hns : u ≤ s+q := by unfold q at *; omega
  have hpoly : ((value i : Nat) : Int) = polynomial i := by
    simp [value, polynomial]
  have hc : (((s+q-u)%q : Nat):Int) = low p u i := by
    rw [← Int.ofNat_mod_ofNat, Int.ofNat_sub hns]
    have hs : (s:Int) = polynomial i % (q:Int) := by
      unfold s
      rw [← Int.ofNat_mod_ofNat, hpoly]
    simp only [Int.natCast_add, hs]
    rw [show polynomial i % (q:Int) + (q:Int) - (u:Int) =
      (polynomial i % (q:Int) - (u:Int)) + (q:Int) from by omega,
      Int.add_emod_right, Int.emod_sub_emod]
    simp [q, low]
  change decide ((s+q-u)%q<w) = true ↔ _
  rw [decide_eq_true_iff]
  omega

private def Bad (p w : Nat) (c W : Int) (u i : Nat) : Prop :=
  i+1<2*p ∧ u<2*p ∧ low p u i < w ∧ low p u ((i:Int)+1) < w ∧
    mark c p u ((i:Int)+1) - mark c p u i ≤ W

private instance instBad (p w : Nat) (c W : Int) (u i : Nat) : Decidable (Bad p w c W u i) := by
  unfold Bad
  infer_instance

private def row (p w : Nat) (c W : Int) (vs : List Nat) (nd : vs.Nodup) (u : Nat) : Arc where
  origin := u
  eligible := vs.filter (fun i => accepts (2*p) (value i % (2*p)) w u)
  distinct := List.Nodup.sublist List.filter_sublist nd
  bad := ((originList (2*p)).filter fun i => decide (Bad p w c W u i)).map fun i => (i,i+1)

private theorem edge_mem {p w u : Nat} {c W : Int} {vs : List Nat} {nd : vs.Nodup} {e : Edge} :
    e ∈ (row p w c W vs nd u).bad ↔ e.2=e.1+1 ∧ Bad p w c W u e.1 := by
  constructor
  · intro he
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp he
    cases eq
    exact ⟨rfl, of_decide_eq_true (List.mem_filter.mp hi).2⟩
  · rintro ⟨h, hb⟩
    apply List.mem_map.mpr
    refine ⟨e.1, List.mem_filter.mpr ⟨range_mem.mpr (by have := hb.1; omega), decide_eq_true hb⟩, ?_⟩
    exact Prod.ext rfl h.symm

private theorem edges_distinct (p w u : Nat) (c W : Int) (vs : List Nat) (nd : vs.Nodup) :
    (row p w c W vs nd u).bad.Nodup :=
  List.Pairwise.map _ (fun _ _ hab he => hab (congrArg Prod.fst he))
    (List.Nodup.sublist List.filter_sublist (range_nodup _))

private theorem tagged_distinct (us : List Nat) (hs : us.Nodup) (mk : Nat → Arc)
    (ho : ∀ u, (mk u).origin=u) (hd : ∀ u, (mk u).bad.Nodup) :
    (occurrences (us.map mk)).Nodup := by
  induction us with
  | nil => exact List.nodup_nil
  | cons u us ih =>
    obtain ⟨hu,ht⟩ := List.nodup_cons.mp hs
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun a b hab he => hab (congrArg Prod.snd he)) (hd u), ih ht, ?_⟩
    intro a ha b hb he
    obtain ⟨e, _, ea⟩ := List.mem_map.mp ha
    obtain ⟨R, hr, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp hr
    obtain ⟨f, _, fb⟩ := List.mem_map.mp hb
    subst R
    have hvu := congrArg Prod.fst (ea.trans (he.trans fb.symm))
    change (mk u).origin=(mk v).origin at hvu
    rw [ho,ho] at hvu
    exact hu (hvu.symm ▸ hv)

private def actual {p w : Nat} {c W : Int} {u i : Nat} (h : Bad p w c W u i) :
    BadEdge p c W w :=
  ⟨i, u, by omega, by have := h.1; omega, by omega, by have := h.2.1; omega,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- An actual finite allocation step. Only the available residue classes, the width,
and its numerical quota are supplied. Both physical lifts, every circular origin,
the eligible masks, and the bad physical adjacency list are constructed. -/
theorem select {p w n k : Nat} {c W : Int} (free : List Nat) (nd : free.Nodup)
    (freeBound : ∀ i ∈ free, i<p) (hp : 0<p) (hodd : (p:Int)%2=1) (hw : w≤2*p)
    (hwidth : (w:Int)=c-W+2*(n:Int)) (heven : (w:Int)%2=0)
    (quota : k≤(free.length*w-n*n+(p-1))/p) :
    ∃ u < 2*p, ∃ chosen : List Nat, chosen.Nodup ∧ chosen.length=k ∧
      (∀ i ∈ chosen, i ∈ physical p free ∧ low p u i < w) ∧
      (∀ i ∈ chosen, i+1 ∈ chosen → W < mark c p u ((i:Int)+1) - mark c p u i) := by
  obtain ⟨unique, size, valid⟩ := physical_ok p free nd freeBound
  let vs := physical p free
  let mk := row p w c W vs unique
  let rows := (originList (2*p)).map mk
  have hr : ∀ a ∈ rows, ∃ u<2*p, a=mk u := by
    intro a ha
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp ha
    exact ⟨u,range_mem.mp hu,eq.symm⟩
  have he : ∀ x ∈ occurrences rows, x.2.2=x.2.1+1 ∧ Bad p w c W x.1 x.2.1 := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hx
    obtain ⟨u,_,rfl⟩ := hr _ ha
    cases eq
    exact edge_mem.mp he
  let code (x : Nat × Edge) := if h : Bad p w c W x.1 x.2.1 then
    (edgeCode (by omega) hwidth heven (actual h)).val else 0
  have bound : ∀ x ∈ occurrences rows, code x<2*(n*n) := by
    intro x hx
    have h := (he x hx).2
    simp only [code, dif_pos h]
    exact Fin.isLt _
  have inj : ∀ x ∈ occurrences rows, ∀ y ∈ occurrences rows, code x=code y → x=y := by
    intro x hx y hy eq
    obtain ⟨sx,bx⟩ := he x hx
    obtain ⟨sy,by'⟩ := he y hy
    simp only [code, dif_pos bx, dif_pos by'] at eq
    have hh := edgeCode_injective (by omega) hodd hwidth heven (actual bx) (actual by') (Fin.ext eq)
    have h1 := congrArg BadEdge.u hh
    have h2 := congrArg BadEdge.i hh
    change (x.1:Int)=(y.1:Int) at h1
    change (x.2.1:Int)=(y.2.1:Int) at h2
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  obtain ⟨a,ha,chosen,hk,hd,els,good⟩ := select_exact_quota p free.length w n k hp rows
    (by simp [rows, originList_length]) vs size
    (fun u i => accepts (2*p) (value i%(2*p)) w u)
    (by intro a ha; obtain ⟨_,_,rfl⟩ := hr a ha; rfl)
    (by intro i _; exact exact_origin_frequency _ _ _ (Nat.mod_lt _ (by omega)) hw mk (fun _ => rfl))
    code (tagged_distinct _ (range_nodup _) mk (fun _ => rfl) (fun _ => edges_distinct _ _ _ _ _ _ _))
    bound inj quota
  obtain ⟨u,hu,rfl⟩ := hr _ ha
  have hchosen : ∀ i ∈ chosen, i∈vs ∧ low p u i < w := by
    intro i hi
    have hh := List.mem_filter.mp (els i hi)
    exact ⟨hh.1, (accepts_iff hp hu).mp hh.2⟩
  refine ⟨u,hu,chosen,hd,hk,hchosen,?_⟩
  intro i hi hi1
  by_cases hs : mark c p u ((i:Int)+1) - mark c p u i ≤ W
  · have a := hchosen i hi
    have b := hchosen (i+1) hi1
    have hb : Bad p w c W u i := ⟨valid (i+1) b.1,hu,a.2,by simpa using b.2,hs⟩
    exact False.elim (good (i,i+1) (edge_mem.mpr ⟨rfl,hb⟩) ⟨hi,hi1⟩)
  · omega

end Erdos39.TwoLiftFiniteSelection
