import RamseyNativeFolkman
import RamseyMatchingCensus

namespace Erdos77Matched

open Erdos77Binary (Cube)
open Erdos77ExtensionRows (Mask size size_sum wordRow)
open Erdos77CliqueIndependence (monoHit monoFamily)
open Erdos77Face (fixedCell fixedCell_of)
open Erdos77CycleGap (bit)

private def setMask {n : ℕ} (s : Finset (Fin n)) (i : ℕ) : Bool :=
  if hi:i<n then decide (⟨i,hi⟩∈s) else false

private theorem setMask_size {n : ℕ} (s : Finset (Fin n)) : size n (setMask s)=s.card := by
  rw [size_sum]
  have val (i : Fin n) : (if setMask s i then 1 else 0 : ℕ)=(if i∈s then 1 else 0) := by
    simp [setMask,i.isLt]
  rw [Finset.sum_congr rfl (fun i _ => val i),Finset.sum_boole]
  have filter : (Finset.univ.filter (fun i : Fin n => i∈s))=s := Finset.ext (fun _ => by simp)
  exact congrArg Finset.card filter

private theorem setMask_injective {n : ℕ} : Function.Injective (@setMask n) := by
  intro S T eq
  ext i
  have e:=congrFun eq i.val
  by_cases a:i∈S <;> by_cases b:i∈T <;> simp_all [setMask,i.isLt]

/-- All actual k-cliques in the finite native graph, represented by
their vertex masks. The underlying finsets are enumerated exactly once. -/
noncomputable def cliqueMasks {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : List Mask := by
  classical
  exact (((Finset.univ : Finset (Finset (Fin n))).val.toList.filter (fun s => decide (G.IsNClique k s))).map setMask)

private theorem clue_mem {n r : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hit : G.IsNClique r S) :
    setMask S∈cliqueMasks G r := by
  classical
  have mem : S∈(Finset.univ : Finset (Finset (Fin n))).val.toList :=
    Multiset.mem_toList.mpr (by
      change S∈(Finset.univ : Finset (Finset (Fin n)))
      exact Finset.mem_univ S)
  exact List.mem_map.mpr ⟨S,List.mem_filter.mpr ⟨mem,decide_eq_true hit⟩,rfl⟩

theorem cliqueMasks_rank {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    ∀e∈cliqueMasks G r,size n e=r := by
  classical
  intro e he
  obtain ⟨S,hs,same⟩:=List.mem_map.mp he
  have h : G.IsNClique r S := of_decide_eq_true (List.mem_filter.mp hs).2
  exact same ▸ (setMask_size S).trans h.card_eq

private theorem hit_nonneg (n : ℕ) (e : Mask) (x : Cube n) : 0≤monoHit n e x := by
  have h (c : Bool) : 0≤bit c := by cases c <;> decide
  exact Int.add_nonneg (h _) (h _)

private theorem member_bound (n : ℕ) (F : List Mask) (x : Cube n) :
    0≤monoFamily n F x ∧ ∀e∈F,monoHit n e x≤monoFamily n F x := by
  induction F with
  | nil => simp [monoFamily]
  | cons e es ih =>
    have nonneg:=hit_nonneg n e x
    refine ⟨Int.add_nonneg nonneg ih.1,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with eq|old
    · subst s; change _≤_+_; omega
    · have lo:=ih.2 s old; change _≤_+_; omega

/-- An actual (one-less-than-)Ramsey-order graph with no forbidden
complement clique has a vertex-monochromatic native clique for every
vertex coloring, counted by its concrete finite clique family. -/
theorem actual_clique_cover {n : ℕ} (G : SimpleGraph (Fin n)) (r l : ℕ)
    (pos : 0<r) (two : 2≤l) (blue : Gᶜ.CliqueFree (l+1))
    (large : SimpleGraph.classicalRamsey (r+r+1) (l+1)≤n+1) (x : Cube n) :
    1≤monoFamily n (cliqueMasks G (r+1)) x := by
  classical
  let S : Finset (Fin n):=Finset.univ.filter (fun i => wordRow n x i=true)
  have order : SimpleGraph.classicalRamsey (r+r+1) (l+1)≤Fintype.card (Fin n)+1 := by simpa using large
  have alt:=Erdos77Pivot.classicalRamsey_vertex_folkman G S r r l pos pos two blue order
  have lift (T : Finset (Fin n)) (c : Bool) (h : G.IsNClique (r+1) T)
      (side : ∀i∈T,wordRow n x i=c) : 1≤monoFamily n (cliqueMasks G (r+1)) x := by
    have cell:=fixedCell_of n (setMask T) c x (by
      intro i hi si
      exact side ⟨i,hi⟩ (by simpa [setMask,hi] using si))
    have hat : 1≤monoHit n (setMask T) x := by
      have nz (b : Bool) : 0≤bit b := by cases b <;> decide
      cases c
      · change 1≤bit (fixedCell n (setMask T) true x)+bit (fixedCell n (setMask T) false x)
        rw [cell]; have h':=nz (fixedCell n (setMask T) true x); change 1≤_+1; omega
      · change 1≤bit (fixedCell n (setMask T) true x)+bit (fixedCell n (setMask T) false x)
        rw [cell]; have h':=nz (fixedCell n (setMask T) false x); change 1≤1+_; omega
    exact Int.le_trans hat ((member_bound n _ x).2 _ (clue_mem G T h))
  rcases alt with ⟨T,sub,h⟩|⟨T,sub,h⟩
  · exact lift T true h (fun i hi => (Finset.mem_filter.mp (sub hi)).2)
  · apply lift T false h
    intro i hi
    have off:=Finset.mem_compl.mp (sub hi)
    cases b:wordRow n x i
    · rfl
    · exact (off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)).elim

/-- Actual Ramsey threshold and actual graph cliques imply the
matching-transversal bound, with arbitrary singleton and paired
blocks in the finite enumeration. -/
theorem classicalRamsey_matching_census (R : Matching) (G : SimpleGraph (Fin (vertices R))) (r l : ℕ)
    (pos : 0<r) (two : 2≤l) (blue : Gᶜ.CliqueFree (l+1))
    (large : SimpleGraph.classicalRamsey (r+r+1) (l+1)≤vertices R+1) :
    (2:Int)^r≤transversalCount R (cliqueMasks G (r+1)) :=
  matching_avoids_many R r _ (cliqueMasks_rank G (r+1)) (actual_clique_cover G r l pos two blue large)

end Erdos77Matched

#print axioms Erdos77Matched.cliqueMasks_rank
#print axioms Erdos77Matched.actual_clique_cover
#print axioms Erdos77Matched.classicalRamsey_matching_census
