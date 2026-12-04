import GhostSwitch
import GhostStatistic

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostThreshold
open WastlundGhostEdge WastlundGhostDeletion WastlundGhostStatistic WastlundGhostSwitch

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

theorem smallerLe (k : ℕ) (S : Set C) (b : C) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c,0≤w r c) (hx : ∀ c,0≤x c) (p v : Finset (Edge R C))
    (hp : best (small k S b) w x p) (hv : v∈family (k+1) S) :
    amount w x p ≤ amount w x v := by
  classical
  have hv₀ : v.Nonempty := Finset.card_pos.mp (by rw [hv.2.1]; omega)
  have pick : ∃ e∈v, ∀ f∈v, f.2=b → f=e := by
    by_cases hb : ∃ e∈v,e.2=b
    · obtain ⟨e,he,heq⟩ := hb
      exact ⟨e,he,fun f hf hfq => hv.1.col hf he (hfq.trans heq.symm)⟩
    · obtain ⟨e,he⟩ := hv₀
      exact ⟨e,he,fun f hf hfq => (hb ⟨f,hf,hfq⟩).elim⟩
  obtain ⟨e,he,hpick⟩ := pick
  let t := v.erase e
  have hsub : t ⊆ v := Finset.erase_subset _ _
  have hn : e ∉ t := Finset.notMem_erase _ _
  have ht : t ∈ small k S b :=
    ⟨⟨hv.1.mono hsub,by simp [t,Finset.card_erase_of_mem he,hv.2.1],
       fun c hc => hv.2.2 c (hsub hc)⟩,fun f hf hfb => hn ((hpick f (hsub hf) hfb) ▸ hf)⟩
  apply (hp.2 t ht).trans
  have pos (f : Edge R C) : 0 ≤ f.1.elim (x f.2) (fun r => w r f.2) := by
    rcases f with ⟨o,c⟩
    cases o with
    | none => exact hx c
    | some r => exact hw r c
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => pos f)

theorem updateUnique (F : Set (Finset (Edge R C))) (S : Set C) (b : C) (hb : b∉S)
    (hF : ∀ s∈F,enabled S s) (w : R → C → ℝ) (x : C → ℝ) (y : ℝ)
    (v : Finset (Edge R C)) (hv : uniqueBest F w x v) :
    uniqueBest F w (Function.update x b y) v := by
  classical
  have priceEq (s) (hs : s∈F) : amount w (Function.update x b y) s=amount w x s :=
    samePrice S w _ x (fun c hc => Function.update_of_ne (show c ≠ b from fun h => hb (h ▸ hc)) _ _) s (hF s hs)
  have he (s) : best F w (Function.update x b y) s ↔ best F w x s := by
    constructor
    · rintro ⟨hs,hm⟩
      exact ⟨hs,fun t ht => by simpa only [priceEq s hs,priceEq t ht] using hm t ht⟩
    · rintro ⟨hs,hm⟩
      exact ⟨hs,fun t ht => by rw [priceEq s hs,priceEq t ht]; exact hm t ht⟩
  exact ⟨(he _).mpr hv.1,fun s hs => hv.2 s ((he _).mp hs)⟩

theorem below (k : ℕ) (S : Set C) (b : C) (hb : b ∉ S) (w : R → C → ℝ) (x : C → ℝ)
    (p v : Finset (Edge R C)) (hp : uniqueBest (small k S b) w x p)
    (hv : uniqueBest (family (k+1) S) w x v) (hlt : x b + amount w x p < amount w x v) :
    uniqueBest (family (k+1) (insert b S)) w x (insert (none,b) p) := by
  have h := cheapGhostWins k S b hb w x p v hp.1 hv.1 hlt
  refine ⟨h.1,?_⟩
  intro t ht
  obtain ⟨q,hq,rfl⟩ := h.2 t ht
  rw [hp.2 q hq]

theorem above (k : ℕ) (S : Set C) (b : C) (hb : b ∉ S) (w : R → C → ℝ) (x : C → ℝ)
    (p v : Finset (Edge R C)) (hp : uniqueBest (small k S b) w x p)
    (hv : uniqueBest (family (k+1) S) w x v) (hlt : amount w x v < x b + amount w x p) :
    uniqueBest (family (k+1) (insert b S)) w x v := by
  have h := expensiveGhostDrops k S b hb w x p v hp.1 hv.1 hlt
  exact ⟨h.1,fun t ht => hv.2 t (h.2 t ht)⟩

end WastlundGhostThreshold
