import FleetHelpers.SidorenkoPatterns

/-! Restriction of a vertex colouring to a fixed edge, with its exact number of extensions. -/

namespace FleetHelpers.ColourRestriction

open Finset FleetHelpers.SidorenkoCover FleetHelpers.SidorenkoPatterns

variable {V : Type*} [DecidableEq V] {q r : ℕ}

def split (E : Finset V) (e : Fin r ≃ E) (q : ℕ) :
    (V → Fin q) ≃ ((Fin r → Fin q) × ({v : V // v ∉ E} → Fin q)) where
  toFun f := (fun i => f (e i), fun v => f v)
  invFun p v := if h : v ∈ E then p.1 (e.symm ⟨v,h⟩) else p.2 ⟨v,h⟩
  left_inv f := by
    funext v
    by_cases h : v ∈ E <;> simp [h]
  right_inv p := by
    rcases p with ⟨f,g⟩
    apply Prod.ext
    · funext i
      simp [(e i).property]
    · funext v
      simp [v.property]

omit [DecidableEq V] in
theorem prefix_card [NeZero q] (E : Finset V) (e : Fin r ≃ E) (f : V → Fin q)
    (j : Fin q) (s : ℕ) :
    (prefixSet univ (fun i : Fin r => f (e i)) j s).card = (prefixSet E f j s).card := by
  let g : Fin r ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : (prefixSet univ (fun i : Fin r => f (e i)) j s).map g = prefixSet E f j s := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(e i).property,(mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨hv,hs⟩ := mem_filter.mp h
      let i := e.symm ⟨v,hv⟩
      have gi : g i = v := congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,
        by change (f (g i)-j).val < s; rwa [gi]⟩,gi⟩
  simpa only [card_map] using congrArg Finset.card eq

omit [DecidableEq V] in
theorem missing_iff [NeZero q] (E : Finset V) (e : Fin r ≃ E) (f : V → Fin q) :
    Missing r f E ↔ Missing r (fun i : Fin r => f (e i)) univ := by
  unfold Missing
  simp only [prefix_card]

/-- At a fixed edge, any colouring outside the edge can extend each bad local pattern. -/
theorem bad_colourings_fraction [Fintype V] {m : ℕ} [NeZero m] [NeZero q]
    (hm : m ≤ q) (E : Finset V) (size : E.card = m+1) :
    q^(m+1) * (univ.filter (fun χ : V → Fin q => Missing (m+1) χ E)).card ≤
      (q*m^m) * Fintype.card (V → Fin q) := by
  let e : Fin (m+1) ≃ E := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let R := {v : V // v ∉ E} → Fin q
  let sep := split E e q
  let B := univ.filter (fun χ : V → Fin q => Missing (m+1) χ E)
  let P := univ.filter (fun f : Fin (m+1) → Fin q => Missing (m+1) f univ)
  have mapEq : B.map sep.toEmbedding = P ×ˢ (univ : Finset R) := by
    ext p
    constructor
    · intro h
      obtain ⟨χ,hχ,rfl⟩ := mem_map.mp h
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(missing_iff E e χ).mp (mem_filter.mp hχ).2⟩,
        mem_univ _⟩
    · intro h
      refine mem_map.mpr ⟨sep.symm p,mem_filter.mpr ⟨mem_univ _,?_⟩,sep.apply_symm_apply p⟩
      apply (missing_iff E e _).mpr
      change Missing (m+1) (sep (sep.symm p)).1 univ
      rw [sep.apply_symm_apply]
      exact (mem_filter.mp (mem_product.mp h).1).2
  have cb : B.card = P.card * Fintype.card R := by
    simpa only [card_map,card_product,card_univ] using congrArg Finset.card mapEq
  have ct : Fintype.card (V → Fin q) = q^(m+1) * Fintype.card R := by
    simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,R] using Fintype.card_congr sep
  change q^(m+1)*B.card ≤ _
  rw [cb,ct]
  calc
    _ = P.card*(q^(m+1)*Fintype.card R) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (bad_assignments_le hm)

end FleetHelpers.ColourRestriction
