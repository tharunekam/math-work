import W868Draft.NormalizedRegistry
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma
import Mathlib.Logic.Equiv.Option

namespace W868.CriticalBlocks

abbrev BlockTag := Option (Fin 4 × Bool)

private def baseOrder : List BlockTag :=
  [none,some (0,true),some (0,false),some (1,true),some (1,false),
    some (2,true),some (2,false),some (3,true),some (3,false)]

private def tagEquiv (p : Equiv.Perm (Fin 4)) : BlockTag ≃ BlockTag :=
  (p.prodCongr (Equiv.refl Bool)).optionCongr

/-- Center, then colors in registry order, with neighbors before non-neighbors
within each color. Tags use the original graph coloring's color names. -/
def blockOrder (p : Equiv.Perm (Fin 4)) : List BlockTag := baseOrder.map (tagEquiv p)

def blockWord (size : BlockTag → Nat) (p : Equiv.Perm (Fin 4)) : List BlockTag :=
  (blockOrder p).flatMap fun j => List.replicate (size j) j

/-- Put all the indices inside each tag in consecutive positions in the exact
order used by the numerical encoder. Each position represents one graph vertex. -/
theorem contiguous_blocks {V : Type*} [Fintype V] (size : BlockTag → Nat)
    (e : (Σ j, Fin (size j)) ≃ V) (p : Equiv.Perm (Fin 4)) :
    ∃ f : Fin (Fintype.card V) ≃ V, ∀ (i : Fin (Fintype.card V)) (j : BlockTag),
      (blockWord size p)[i.val]? = some j → ∃ q, f i = e ⟨j,q⟩ := by
  let order := blockOrder p
  let R := order.sigma (fun j => List.finRange (size j))
  have nd : order.Nodup := (by decide : baseOrder.Nodup).map (tagEquiv p).injective
  have full (j : BlockTag) : j ∈ order := by
    have all : ∀ t : BlockTag, t ∈ baseOrder := by decide
    exact List.mem_map.mpr ⟨(tagEquiv p).symm j,all _,(tagEquiv p).apply_symm_apply j⟩
  have nodup : R.Nodup := List.Nodup.sigma nd (fun j => List.nodup_finRange (size j))
  have onto : Function.Surjective R.get := by
    rintro ⟨j,q⟩
    have present : Sigma.mk j q ∈ R := List.mem_sigma.mpr ⟨full j,List.mem_finRange q⟩
    obtain ⟨i,hi,hit⟩ := List.getElem_of_mem present
    exact ⟨⟨i,hi⟩,hit⟩
  let rank : Fin R.length ≃ (Σ j, Fin (size j)) :=
    Equiv.ofBijective R.get ⟨fun _ _ h => nodup.get_inj_iff.mp h,onto⟩
  have len : R.length = Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (rank.trans e)
  have tags : R.map Sigma.fst = blockWord size p := by
    simp only [R,List.sigma,List.map_flatMap,List.map_map,Function.comp_def,
      List.map_const',List.length_finRange,blockWord,order]
  let castIndex := finCongr len.symm
  let f := castIndex.trans (rank.trans e)
  refine ⟨f,?_⟩
  intro i j given
  let index := castIndex i
  let row := rank index
  have mem : R[i.val]? = some row := List.getElem?_eq_getElem (show i.val < R.length by
    rw [len]
    exact i.isLt)
  have agree : row.1 = j := by
    rw [← tags,List.getElem?_map,mem] at given
    exact Option.some.inj given
  have applied : f i = e row := rfl
  rcases row with ⟨a,q⟩
  change a = j at agree
  subst j
  exact ⟨q,applied⟩

private theorem first_tag (size : BlockTag → Nat) (p : Equiv.Perm (Fin 4)) (one : size none = 1) :
    (blockWord size p)[0]? = some none := by
  change (List.replicate (size none) none ++ _)[0]? = some none
  rw [one]
  rfl

/-- Every normalized critical graph admits the actual integer vertex indexing
of a listed SAT profile, including all prescribed center and same-color edges. -/
theorem normalized_contiguous_registry {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (c : V → Fin 4)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (seen : ∀ i : Fin 4, ∃ y, G.Adj v y ∧ c y = i)
    (order : Fintype.card V = 11 ∨ Fintype.card V = 12 ∨ Fintype.card V = 13)
    (budget : Fintype.card V * Nat.card (G.neighborSet v) ≤ 56) :
    ∃ (size : BlockTag → Nat) (p : Equiv.Perm (Fin 4)) (f : Fin (Fintype.card V) ≃ V),
      (fourVector (fun i => size (some (p i,true)) + size (some (p i,false))),
       fourVector (fun i => size (some (p i,true)))) ∈ W868.SatProfiles.registry (Fintype.card V) ∧
      size none = 1 ∧
      (∀ i : Fin (Fintype.card V), i.val = 0 → f i = v) ∧
      (∀ (i : Fin (Fintype.card V)) (a : Fin 4) (b : Bool), (blockWord size p)[i.val]? = some (some (p a,b)) →
        f i ≠ v ∧ c (f i) = p a ∧ (G.Adj v (f i) ↔ b = true)) ∧
      (∀ (i j : Fin (Fintype.card V)) (a : Fin 4) (b d : Bool), (blockWord size p)[i.val]? = some (some (p a,b)) →
        (blockWord size p)[j.val]? = some (some (p a,d)) → ¬ G.Adj (f i) (f j)) := by
  obtain ⟨size,e,p,listed,one,center,props,independent⟩ :=
    normalized_registry G v c off seen order budget
  obtain ⟨f,rows⟩ := contiguous_blocks size e p
  refine ⟨size,p,f,listed,one,?_,?_,?_⟩
  · intro i zero
    obtain ⟨q,eq⟩ := rows i none (by rw [zero]; exact first_tag size p one)
    exact eq.trans (center q)
  · intro i a b h
    obtain ⟨q,eq⟩ := rows i _ h
    rw [eq]
    exact props a b q
  · intro i j a b d hi hj
    obtain ⟨q,eq⟩ := rows i _ hi
    obtain ⟨r,er⟩ := rows j _ hj
    rw [eq,er]
    exact independent a b d q r

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.contiguous_blocks
#print axioms W868.CriticalBlocks.normalized_contiguous_registry
