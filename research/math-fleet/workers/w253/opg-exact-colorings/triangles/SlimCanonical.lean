import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Option
import Aesop

open scoped Sym2

namespace OMA.S_opg_exact_colorings_of_graphs

/-- The set of colors used on the edges inside `S`. -/
def colorsOn {c : ℕ} (col : Sym2 ℕ → Fin c) (S : Set ℕ) : Set (Fin c) :=
  {k | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col s(x, y) = k}

/-- `P(c, m)`: every exact `c`-coloring of the edges of `K_ℕ` has an infinite complete subgraph
colored with exactly `m` colors. -/
def P (c m : ℕ) : Prop :=
  ∀ col : Sym2 ℕ → Fin c, colorsOn col Set.univ = Set.univ →
    ∃ S : Set ℕ, S.Infinite ∧ (colorsOn col S).ncard = m

end OMA.S_opg_exact_colorings_of_graphs

open OMA.S_opg_exact_colorings_of_graphs
namespace OMA.R_opg_exact_colorings_of_graphs_R2

lemma pullback_colors {V : Type} {c : ℕ} (p : ℕ → V) (a : V) (code : Sym2 V → Fin c)
    (S : Set ℕ) (hS : S.Infinite)
    (hp : ∀ x y, p x = p y → x ≠ y → p x = a)
    (hcore : {x | p x ≠ a}.Finite) :
    colorsOn (code ∘ Sym2.map p) S =
      {code s(a,a)} ∪ {k | ∃ u ∈ p '' S, ∃ v ∈ p '' S, u ≠ v ∧ code s(u,v) = k} := by
  ext k
  simp only [colorsOn, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    change code s(p x,p y) = code s(a,a) ∨ _
    by_cases he : p x = p y
    · left
      rw [← he, hp x y he hxy]
    · exact Or.inr ⟨p x,⟨x,hx,rfl⟩,p y,⟨y,hy,rfl⟩,he,rfl⟩
  · rintro (rfl | ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hxy,rfl⟩)
    · have hi : (S \ {x | p x ≠ a}).Infinite := hS.sdiff hcore
      have ⟨x,hx,y,hy,hne⟩ := hi.nontrivial
      have hxa : p x = a := by simpa using hx.2
      have hya : p y = a := by simpa using hy.2
      refine ⟨x,hx.1,y,hy.1,hne,?_⟩
      change code s(p x,p y) = _
      rw [hxa,hya]
    · exact ⟨x,hx,y,hy,fun h => hxy (congrArg p h),rfl⟩

lemma P_implies_finite {c m : ℕ} (hP : P c m) (n : ℕ)
    (code : Sym2 (Option (Fin n)) → Fin c)
    (hexact : {code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k} = Set.univ) :
    ∃ U : Set (Option (Fin n)), none ∈ U ∧
      ({code s(none,none)} ∪ {k | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ code s(u,v)=k}).ncard = m := by
  let p (i : ℕ) : Option (Fin n) := if h : i < n then some ⟨i,h⟩ else none
  have hps : Function.Surjective p := by
    intro u
    cases u with
    | none => exact ⟨n, by simp [p]⟩
    | some v => exact ⟨v.val, by simp [p, v.isLt]⟩
  have hpeq (x y : ℕ) (he : p x = p y) (hne : x ≠ y) : p x = none := by
    by_cases hx : x < n
    · by_cases hy : y < n
      · simp [p,hx,hy,Fin.ext_iff] at he
        exact (hne he).elim
      · simp [p,hx,hy] at he
    · simp [p,hx]
  have hpfinite : {x | p x ≠ none}.Finite :=
    (Set.finite_lt_nat n).subset (fun x hx => by
      by_contra hn
      change ¬ x < n at hn
      exact hx (by simp [p, hn]))
  have huniv : p '' (Set.univ : Set ℕ) = Set.univ := Set.image_univ_of_surjective hps
  have hcol : colorsOn (code ∘ Sym2.map p) Set.univ = Set.univ := by
    rw [pullback_colors p none code _ Set.infinite_univ hpeq hpfinite, huniv, ← hexact]
    simp
  obtain ⟨S, hS, hcolors⟩ := hP _ hcol
  refine ⟨p '' S, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := (hS.sdiff hpfinite).nonempty
    exact ⟨x,hx.1,by simpa using hx.2⟩
  · rwa [pullback_colors p none code S hS hpeq hpfinite] at hcolors


/-- Computes the colors on a finite marked graph by enumerating ordered pairs. -/
lemma finite_color_check {n c : ℕ} (code : Sym2 (Option (Fin n)) → Fin c)
    (U : Finset (Option (Fin n))) :
    (↑(insert (code s(none,none))
      (((U ×ˢ U).filter (fun p => p.1 ≠ p.2)).image (fun p => code s(p.1,p.2)))) :
        Set (Fin c)) =
    {code s(none,none)} ∪
      {k | ∃ u ∈ (U : Set _), ∃ v ∈ (U : Set _), u ≠ v ∧ code s(u,v)=k} := by
  ext k
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  apply or_congr Iff.rfl
  exact ⟨
    fun ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hne⟩,hcol⟩ => ⟨u,hu,v,hv,hne,hcol⟩,
    fun ⟨u,hu,v,hv,hne,hcol⟩ => ⟨(u,v),⟨⟨hu,hv⟩,hne⟩,hcol⟩⟩

lemma explicitPattern_avoids {n c m : ℕ} (code : Sym2 (Option (Fin n)) → Fin c)
    (all :
      (let U := (Finset.univ : Finset (Option (Fin n)))
       insert (code s(none,none))
         (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))) =
        Finset.univ)
    (avoid : ∀ U : Finset (Option (Fin n)), none ∈ U →
      (insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))).card ≠ m) :
    ¬ P c m := by
  classical
  intro hp
  have h : {code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k} = Set.univ := by
    have hf := finite_color_check code Finset.univ
    simp only [Finset.univ_product_univ] at hf all
    rw [all] at hf
    simpa using hf.symm
  obtain ⟨U, hU, hcol⟩ := P_implies_finite hp n code h
  let F := (Set.toFinite U).toFinset
  have hFU : (F : Set (Option (Fin n))) = U := Set.Finite.coe_toFinset _
  have hnone : none ∈ F := by simpa only [← Finset.mem_coe, hFU] using hU
  have hF := finite_color_check code F
  rw [hFU] at hF
  exact avoid F hnone (by rw [← Set.ncard_coe_finset, hF, hcol])


end OMA.R_opg_exact_colorings_of_graphs_R2

open Finset
namespace OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

lemma pal_mem {V C : Type*} [DecidableEq V] [DecidableEq C] (edge : V → V → C)
    (d k : C) (U : Finset V) :
    k ∈ insert d (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2) ↔
      k=d ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ edge u v=k := by
  simp only [mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

lemma transfer {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {c m : ℕ} (hn : Fintype.card V ≤ 2*c) (hc : Fintype.card C=c)
    (edge : Option V → Option V → C) (sym : ∀ i j, edge i j=edge j i)
    (valid :
      let pal := fun U : Finset (Option V) =>
        insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
      pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m) :
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) => insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color univ=univ ∧ ∀ U, none∈U → (color U).card≠m := by
  classical
  let t := (Fintype.equivFin V).symm.optionCongr
  let f := Fintype.equivFinOfCardEq hc
  let code := Sym2.lift ⟨fun i j => f (edge (t i) (t j)), fun i j => congrArg f (sym _ _)⟩
  let pal := fun U : Finset (Option V) => insert (edge none none)
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => edge p.1 p.2)
  let pal' := fun U : Finset (Option (Fin (Fintype.card V))) => insert (code s(none,none))
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => code s(p.1,p.2))
  have tt : t none=none := rfl
  have co (U) : pal' U = (pal (U.image t)).image f := by
    ext k
    change k∈insert _ _ ↔ k∈(pal _).image f
    rw [pal_mem (fun u v => code s(u,v)),mem_image]
    simp only [pal,pal_mem,mem_image]
    change (k=f (edge none none) ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ f (edge (t u) (t v))=k) ↔ _
    constructor
    · rintro (rfl|⟨u,hu,v,hv,hn,hk⟩)
      · exact ⟨_,Or.inl rfl,rfl⟩
      · exact ⟨_,Or.inr ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,t.injective.ne hn,rfl⟩,hk⟩
    · rintro ⟨k',h,rfl⟩
      rcases h with rfl|⟨u,⟨i,hi,rfl⟩,v,⟨j,hj,rfl⟩,hne,hk⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,hi,j,hj,fun e => hne (congrArg t e),congrArg f hk⟩
  change pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m at valid
  refine ⟨Fintype.card V,hn,code,?_,?_⟩
  · change pal' univ=univ
    rw [co,Finset.image_univ_equiv,valid.1,Finset.image_univ_equiv]
  · intro U hU
    change (pal' U).card ≠ m
    rw [co,card_image_of_injective _ f.injective]
    apply valid.2
    exact tt ▸ mem_image_of_mem t hU

end OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

namespace OMA.R_opg_exact_colorings_of_graphs_R2

theorem avoid_of_finite {c m : Nat} (h :
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) => insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color univ=univ ∧ ∀ U, none∈U → (color U).card≠m) : ¬ P c m := by
  obtain ⟨n,_,code,ha,hb⟩ := h
  exact explicitPattern_avoids code ha hb

end OMA.R_opg_exact_colorings_of_graphs_R2
