import RaylessDiagonalFamily
import StrongUniversalFamily

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph Set
open scoped Cardinal

/-- All graphs in a universal family must themselves be rayless. -/
def StrongRaylessFamily (I V : Type) : Prop :=
  ∃ H : I → SimpleGraph V, (∀ i, ¬ HasRay (H i)) ∧ ∀ G : SimpleGraph V, ¬ HasRay G →
    ∃ i, ∃ e : V ↪ V, ∀ x y, (H i).Adj (e x) (e y) ↔ G.Adj x y

def WeakRaylessFamily (I V : Type) : Prop :=
  ∃ H : I → SimpleGraph V, (∀ i, ¬ HasRay (H i)) ∧ ∀ G : SimpleGraph V, ¬ HasRay G →
    ∃ i, ∃ e : V ↪ V, ∀ {x y}, G.Adj x y → (H i).Adj (e x) (e y)

theorem StrongRaylessFamily.weak {I V : Type} (h : StrongRaylessFamily I V) :
    WeakRaylessFamily I V := by
  obtain ⟨H,no,all⟩ := h
  refine ⟨H,no,fun G miss => ?_⟩
  obtain ⟨i,e,law⟩ := all G miss
  exact ⟨i,e,fun edge => (law _ _).mpr edge⟩

theorem WeakRaylessFamily.cardinal_lower_bound {I V : Type} [Infinite V]
    (h : WeakRaylessFamily I V) : Order.succ #V ≤ #I := by
  apply Order.succ_le_iff.mpr
  by_contra! small
  obtain ⟨H,no,all⟩ := h
  obtain ⟨D,rayless,escapes⟩ := rayless_diagonal_on_same_carrier small H no
  obtain ⟨i,e,maps⟩ := all D rayless
  exact escapes i ⟨e,maps⟩

/-- Every index set at least as large as the successor cardinal supports
an induced-universal family. Empty graphs fill the unused indices. -/
theorem strongRaylessFamily_of_succ_le {I V : Type} [LinearOrder V] [Infinite V]
    (large : Order.succ #V ≤ #I) : StrongRaylessFamily I V := by
  classical
  let K := (Order.succ #V).ord.ToType
  obtain ⟨j⟩ := (Cardinal.le_def K I).mp (by simpa only [K,Cardinal.mk_toType,Cardinal.card_ord] using large)
  obtain ⟨H,no,all⟩ := rayless_strong_universal_family (V := V)
  let F (i : I) : SimpleGraph V := if h : ∃ k, j k = i then H h.choose else ⊥
  have read (k : K) : F (j k) = H k := by
    have h : ∃ l, j l = j k := ⟨k,rfl⟩
    simp only [F,h,↓reduceDIte]
    rw [j.injective h.choose_spec]
  refine ⟨F,?_,?_⟩
  · intro i
    by_cases h : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := h
      rw [read]
      exact no k
    · simp only [F,h,↓reduceDIte]
      rintro ⟨f,_,edges⟩
      exact edges 0
  · intro G miss
    obtain ⟨k,e,emb⟩ := all G miss
    exact ⟨j k,e,fun x y => by rw [read]; exact emb x y⟩

/-- Exact weak and strong universality numbers on every infinite carrier.
This gives a direct masked finite-set construction for the strong
universality theorem of Aurichi and Pinto (arXiv:2512.15612). -/
theorem rayless_universality_cardinals (I V : Type) [LinearOrder V] [Infinite V] :
    (StrongRaylessFamily I V ↔ Order.succ #V ≤ #I) ∧
    (WeakRaylessFamily I V ↔ Order.succ #V ≤ #I) :=
  ⟨⟨fun h => h.weak.cardinal_lower_bound,strongRaylessFamily_of_succ_le⟩,
   ⟨WeakRaylessFamily.cardinal_lower_bound,fun h => (strongRaylessFamily_of_succ_le h).weak⟩⟩

end OrdinalRay

#print axioms OrdinalRay.StrongRaylessFamily.weak
#print axioms OrdinalRay.WeakRaylessFamily.cardinal_lower_bound
#print axioms OrdinalRay.strongRaylessFamily_of_succ_le
#print axioms OrdinalRay.rayless_universality_cardinals
