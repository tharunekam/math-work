/- SPDX-License-Identifier: Apache-2.0 -/
import W19LimitAlphabetSum
import W19PinningLimit
import W19NeighborhoodPruning
import Mathlib.Data.Nat.Nth

/-! A countably branching well-founded presentation of every countable
omega power whose full type survives arbitrary recursively infinite thinning. -/
namespace W19PersistentOrdinalTree
open W19PrefixTree Ordinal Cardinal Set
noncomputable section

def slice (f : ℕ→Tree) (S : Set (Leaf (.node f))) (i : ℕ) : Set (Leaf (f i)) :=
  {x | toLex (⟨i,x⟩ : Sigma (fun n=>Leaf (f n))) ∈ S}

def NoEmpty : Tree → Prop
  | .empty => False
  | .leaf => True
  | .node f => ∀ i,NoEmpty (f i)

def Large : (t : Tree) → Set (Leaf t) → Prop
  | .empty,_ => False
  | .leaf,S => PUnit.unit∈S
  | .node f,S => Set.Infinite {i : ℕ | Large (f i) (slice f S i)}

/-- A strictly increasing sequence cofinal in a countable nonzero limit.
Every infinite subsequence is still cofinal. -/
theorem cofinal_ranks (r : Ordinal.{0}) (hr : Order.IsSuccLimit r) (hc : r.card≤ℵ₀) :
    ∃ s : ℕ→Ordinal.{0}, StrictMono s ∧ (∀ i,s i<r) ∧ ∀ b<r,∃ i,b≤s i := by
  obtain ⟨e,he,onto⟩ := W19LimitAlphabetSum.enumerate r hr.bot_lt hc
  let s : ℕ→Ordinal := Nat.rec (e 0) (fun n prev=>max (prev+1) (e (n+1)))
  have recs (n : ℕ) : s (n+1)=max (s n+1) (e (n+1)) := rfl
  have m : StrictMono s := strictMono_nat_of_lt_succ (fun n=>by
    rw [recs]; exact (Order.lt_succ _).trans_le (le_max_left ..))
  have small (n : ℕ) : s n<r := by
    induction n with
    | zero => exact he 0
    | succ n ih => exact max_lt (hr.succ_lt ih) (he _)
  refine ⟨s,m,small,?_⟩
  intro b hb
  obtain ⟨i,rfl⟩ := onto b hb
  exact ⟨i,by cases i with
    | zero => exact le_rfl
    | succ n => exact le_max_right ..⟩

theorem node_upper (f : ℕ→Tree) (r : Ordinal.{0})
    (small : ∀ i,typeLT (Leaf (f i)) < ω^r) : typeLT (Leaf (.node f)) ≤ ω^r := by
  apply W19PinningSuccessor.type_le_of_monotone_small_fibers (ω^r)
    (opow_pos _ omega0_pos) (isPrincipal_add_omega0_opow _) W19LimitAlphabetSum.key
  · intro x y h
    rcases Sigma.Lex.le_def.mp h with h|⟨h,_⟩
    · exact h.le
    · exact h.le
  · intro i
    exact (W19LimitAlphabetSum.fiber (fun n=>Leaf (f n)) i).trans_lt (small i)

theorem slice_le (f : ℕ→Tree) (S : Set (Leaf (.node f))) (i : ℕ) :
    typeLT (slice f S i)≤typeLT S := by
  let inject (v : slice f S i) : S := ⟨toLex ⟨i,v.1⟩,v.2⟩
  exact W19NeighborhoodPruning.monoBound inject fun v w h=>Sigma.Lex.right _ _ h

/-- Infinitely many full-size slices contribute a right factor omega, in
their original increasing child order. -/
theorem repeated_lower (f : ℕ→Tree) (S : Set (Leaf (.node f))) (a : Ordinal.{0})
    (I : Set ℕ) (hi : I.Infinite) (types : ∀ i∈I,typeLT (slice f S i)=a) :
    a*ω≤typeLT S := by
  classical
  let n := Nat.nth (·∈I)
  have hn : StrictMono n := Nat.nth_strictMono hi
  have val (i : ℕ) : typeLT (slice f S (n i))=a := types _ (Nat.nth_mem_of_infinite hi i)
  let e (i : ℕ) : a.ToType ≃o (slice f S (n i)) := OrderIso.ofRelIsoLT
    (Classical.choice (Ordinal.type_eq.mp ((type_toType a).trans (val i).symm)))
  let g (p : ℕ ×ₗ a.ToType) : S :=
    ⟨toLex ⟨n (ofLex p).1,(e (ofLex p).1 (ofLex p).2).1⟩,(e _ _).2⟩
  have hm : StrictMono g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases Prod.Lex.lt_iff.mp h with h|⟨h,hh⟩
    · exact Sigma.Lex.left _ _ (hn h)
    · change i=j at h
      subst j
      exact Sigma.Lex.right _ _ ((e i).strictMono hh)
  have bound := W19NeighborhoodPruning.monoBound g hm
  rw [W19PinningLimit.type_lexProduct,Ordinal.type_toType,Ordinal.type_nat_lt] at bound
  exact bound

private def Spec (t : Tree) (r : Ordinal.{0}) :=
  NoEmpty t ∧ Large t Set.univ ∧ typeLT (Leaf t)=ω^r ∧
    ∀ S : Set (Leaf t),Large t S → typeLT S=ω^r

private theorem node_spec (f : ℕ→Tree) (r : Ordinal.{0}) (no : ∀i,NoEmpty (f i))
    (child : ∀i,Large (f i) Set.univ) (small : ∀i,typeLT (Leaf (f i))<ω^r)
    (lower : ∀S,Large (.node f) S → ω^r≤typeLT S) : Spec (.node f) r := by
  have u : Large (.node f) Set.univ := Set.infinite_univ.mono (fun i _=>child i)
  have ub := node_upper f r small
  exact ⟨no,u,ub.antisymm ((lower _ u).trans (type_set_le _)),
    fun S h=>((type_set_le S).trans ub).antisymm (lower S h)⟩

theorem representsNE (r : Ordinal.{0}) (hc : r.card≤ℵ₀) :
    ∃ t : Tree,NoEmpty t ∧ Large t Set.univ ∧ typeLT (Leaf t)=ω^r ∧
      ∀ S : Set (Leaf t),Large t S → typeLT S=ω^r := by
  classical
  change ∃ t,Spec t r
  induction r using Ordinal.limitRecOn with
  | zero =>
    refine ⟨.leaf,True.intro,Set.mem_univ _,by rw [opow_zero,type_leaf],?_⟩
    intro S hs
    have eq : S=Set.univ := Set.eq_univ_of_forall (fun x=>by cases x; exact hs)
    rw [eq,(OrderIso.Set.univ (α := Leaf .leaf)).ordinalType_congr,opow_zero,type_leaf]
  | add_one r ih =>
    have lt : r<r+1 := Order.lt_succ _
    obtain ⟨t,ne,univ,ty,full⟩ := ih ((Ordinal.card_le_card lt.le).trans hc)
    refine ⟨.node (fun _=>t),node_spec _ _ (fun _=>ne) (fun _=>univ)
      (fun _=>ty.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr lt)) ?_⟩
    intro S h
    rw [opow_add_one]
    exact repeated_lower _ S _ _ h (fun i hi=>full _ hi)
  | limit r hr ih =>
    obtain ⟨s,mono,small,cof⟩ := cofinal_ranks r hr hc
    have pick (i : ℕ) := ih (s i) (small i) ((Ordinal.card_le_card (small i).le).trans hc)
    choose f data using pick
    refine ⟨.node f,node_spec _ _ (fun i=>(data i).1) (fun i=>(data i).2.1)
      (fun i=>(data i).2.2.1.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr (small i))) ?_⟩
    intro S large
    apply (opow_le_of_isSuccLimit omega0_ne_zero hr).mpr
    intro b hb
    obtain ⟨i,le⟩ := cof b hb
    let I := {j | Large (f j) (slice f S j)}
    have inf : I.Infinite := large
    let n := Nat.nth (·∈I)
    have inc : StrictMono n := Nat.nth_strictMono inf
    have mem : n i∈I := Nat.nth_mem_of_infinite inf i
    have eq := (data (n i)).2.2.2 _ mem
    exact ((Ordinal.isNormal_opow one_lt_omega0).monotone
      (le.trans (mono.monotone (inc.id_le i)))).trans (eq ▸ slice_le f S (n i))

theorem represents (r : Ordinal.{0}) (hc : r.card≤ℵ₀) :
    ∃ t : Tree, Large t Set.univ ∧ typeLT (Leaf t)=ω^r ∧
      ∀ S : Set (Leaf t),Large t S → typeLT S=ω^r := by
  obtain ⟨t,_,h⟩ := representsNE r hc
  exact ⟨t,h⟩

end
end W19PersistentOrdinalTree
