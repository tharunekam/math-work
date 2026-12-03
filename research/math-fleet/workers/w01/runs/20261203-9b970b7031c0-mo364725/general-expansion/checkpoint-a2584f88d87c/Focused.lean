import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_364725

/-- A simplicial complex on `Fin m`: nonempty faces, closed under nonempty subsets. -/
def IsComplex {m : ℕ} (X : Finset (Finset (Fin m))) : Prop :=
  (∀ s ∈ X, s.Nonempty) ∧ ∀ s ∈ X, ∀ t : Finset (Fin m), t.Nonempty → t ⊆ s → t ∈ X

/-- Dimension exactly `n`. -/
def HasDim {m : ℕ} (X : Finset (Finset (Fin m))) (n : ℕ) : Prop :=
  (∃ s ∈ X, s.card = n + 1) ∧ ∀ s ∈ X, s.card ≤ n + 1

/-- The orientation sign of the vertex `v` in the face `s`. -/
def sgn {m : ℕ} (s : Finset (Fin m)) (v : Fin m) : ℤ :=
  (-1) ^ (s.filter (· < v)).card

/-- The coefficient of `t` in the boundary of the chain `c`. -/
def bd {m : ℕ} (c : Finset (Fin m) → ℤ) (t : Finset (Fin m)) : ℤ :=
  ∑ v ∈ Finset.univ \ t, sgn (insert v t) v * c (insert v t)

/-- `c` is a `p`-chain of `X`. -/
def IsChain {m : ℕ} (X : Finset (Finset (Fin m))) (p : ℕ) (c : Finset (Fin m) → ℤ) : Prop :=
  ∀ s, c s ≠ 0 → s ∈ X ∧ s.card = p + 1

/-- All reduced integral homology groups `H̃_p`, `p ≥ 0`, vanish. -/
def Acyclic {m : ℕ} (X : Finset (Finset (Fin m))) : Prop :=
  ∀ p : ℕ, ∀ c : Finset (Fin m) → ℤ, IsChain X p c → (∀ t, bd c t = 0) →
    ∃ d : Finset (Fin m) → ℤ, IsChain X (p + 1) d ∧ ∀ s, bd d s = c s

end OMA.S_mo_364725

namespace OMA.R_mo_364725_R1
open OMA.S_mo_364725
theorem bd_add_mul {m : ℕ} (c d : Finset (Fin m) → ℤ) (a : ℤ) (s : Finset (Fin m)) :
    bd (fun t => c t + a * d t) s = bd c s + a * bd d s := by
  simp only [bd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  ac_rfl

theorem sgn_self_insert {m : ℕ} (s : Finset (Fin m)) (v : Fin m) :
    sgn (insert v s) v = sgn s v := by simp [sgn, Finset.filter_insert]

theorem sgn_insert_before {m : ℕ} (s : Finset (Fin m)) {u v : Fin m} (hu : u ∉ s) (hlt : u < v) :
    sgn (insert u s) v = -sgn s v := by
  simp [sgn, Finset.filter_insert, hlt, hu, pow_succ]

theorem sgn_insert_after {m : ℕ} (s : Finset (Fin m)) {u v : Fin m} (h : ¬ u < v) :
    sgn (insert u s) v = sgn s v := by simp [sgn, Finset.filter_insert, h]

theorem sgn_square {m : ℕ} (s : Finset (Fin m)) (v : Fin m) :
    sgn s v * sgn s v = 1 := by
  simp only [sgn, ←mul_pow]
  simp

/-- The two possible deletion orders of two different vertices have opposite signs. -/
theorem bd_bd {m : ℕ} (c : Finset (Fin m) → ℤ) (t : Finset (Fin m)) : bd (bd c) t = 0 := by
  classical
  let S := Finset.univ \ t
  let F (v w : Fin m) : ℤ :=
    if w = v then 0 else sgn (insert v t) v * (sgn (insert w (insert v t)) w * c (insert w (insert v t)))
  have hanti (v : Fin m) (hv : v ∈ S) (w : Fin m) (hw : w ∈ S) : F v w = - F w v := by
    have hv' : v ∉ t := (Finset.mem_sdiff.mp hv).2
    have hw' : w ∉ t := (Finset.mem_sdiff.mp hw).2
    rcases lt_trichotomy v w with h | rfl | h
    · simp only [F, if_neg h.ne', if_neg h.ne, sgn_self_insert,
        sgn_insert_before t hv' h, sgn_insert_after t (not_lt.mpr h.le),
        Finset.insert_comm w v t]
      ring
    · simp [F]
    · simp only [F, if_neg h.ne, if_neg h.ne', sgn_self_insert,
        sgn_insert_before t hw' h, sgn_insert_after t (not_lt.mpr h.le),
        Finset.insert_comm w v t]
      ring
  have hex : bd (bd c) t = ∑ v ∈ S, ∑ w ∈ S, F v w := by
    simp only [bd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hu : Finset.univ \ insert v t = S.erase v := by
      ext w
      simp [S]
    rw [hu, ← Finset.sum_erase_add _ (F v) hv]
    simp only [F, if_pos rfl, add_zero]
    apply Finset.sum_congr rfl
    intro w hw
    rw [if_neg (Finset.ne_of_mem_erase hw)]
  have hzero : (∑ v ∈ S, ∑ w ∈ S, F v w) = -(∑ v ∈ S, ∑ w ∈ S, F v w) := by
    calc
      _ = ∑ v ∈ S, ∑ w ∈ S, -F w v := by
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        exact fun w hw => hanti v hv w hw
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  omega



theorem bd_unit_support {m : ℕ} {f s : Finset (Fin m)} (h : bd (fun s => if f = s then (1 : ℤ) else 0) s ≠ 0) :
    s ⊆ f ∧ f.card = s.card + 1 := by
  classical
  have hx : ∃ v ∈ Finset.univ \ s, f = insert v s := by
    by_contra! no
    apply h
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    simp [no v hv]
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2⟩

theorem bd_unit_insert {m : ℕ} (e : Finset (Fin m)) {u : Fin m} (hu : u ∉ e) :
    bd (fun s => if insert u e = s then (1 : ℤ) else 0) e = sgn (insert u e) u := by
  classical
  unfold bd
  rw [Finset.sum_eq_single u]
  · simp 
  · intro v hv hne
    have hvt : v ∉ e := (Finset.mem_sdiff.mp hv).2
    have hd : insert u e ≠ insert v e := by
      intro eq
      have hm : v ∈ insert u e := eq ▸ Finset.mem_insert_self v e
      exact (Finset.mem_insert.mp hm).elim hne hvt
    simp [hd]
  · simp [hu]

/-- At a free face the boundary has exactly one possibly nonzero summand. -/
theorem bd_at_free {m p : ℕ} {X : Finset (Finset (Fin m))} {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e)
    (c : Finset (Fin m) → ℤ) (hc : IsChain (insert (insert u e) (insert e X)) p c) :
    bd c e = sgn (insert u e) u * c (insert u e) := by
  classical
  unfold bd
  apply Finset.sum_eq_single u
  · intro v hv hne
    have hve : v ∉ e := (Finset.mem_sdiff.mp hv).2
    have hzero : c (insert v e) = 0 := by
      by_contra h
      rcases Finset.mem_insert.mp (hc _ h).1 with hf | hrest
      · have hm : v ∈ insert u e := hf ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hm).elim hne hve
      rcases Finset.mem_insert.mp hrest with hsame | hmem
      · exact hve (hsame ▸ Finset.mem_insert_self _ _)
      · exact hx (hX.2 _ hmem _ he (Finset.subset_insert _ _))
    simp [hzero]
  · simp [hu]

/-- Attaching a free face and a coface whose other facets belong to X preserves acyclicity. -/
theorem acyclic_free_pair {m : ℕ} {X : Finset (Finset (Fin m))} {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (ha : Acyclic X) (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e)
    (hfacets : ∀ s : Finset (Fin m), s ⊆ insert u e → s.card = e.card → s ≠ e → s ∈ X) :
    Acyclic (insert (insert u e) (insert e X)) := by
  classical
  let f := insert u e
  let Y := insert f (insert e X)
  let B := bd (fun s => if f = s then (1 : ℤ) else 0)
  let sign := sgn f u
  have hsign : sign * sign = 1 := sgn_square _ _
  have hbe : B e = sign := bd_unit_insert e hu
  have hfcard : f.card = e.card + 1 := Finset.card_insert_of_notMem hu
  intro p c hc hz
  have hcf : c f = 0 := by
    have hv := bd_at_free hX he hx hu c hc
    rw [hz] at hv
    change 0 = sign * c f at hv
    have h := congrArg (sign * ·) hv
    simpa [←mul_assoc, hsign] using h.symm
  let a := sign * c e
  let c' := fun s => c s + (-a) * B s
  have hcancel : c' e = 0 := by
    change c e + -(sign * c e) * B e = 0
    rw [hbe]
    calc
      _ = c e - (sign * sign) * c e := by ring
      _ = 0 := by rw [hsign]; ring
  have hcycle : ∀ s, bd c' s = 0 := by
    intro s
    change bd (fun t => c t + (-a) * B t) s = 0
    rw [bd_add_mul, hz, bd_bd, mul_zero, add_zero]
  have hsupp : IsChain X p c' := by
    intro s hs
    have hse : s ≠ e := fun h => hs (h ▸ hcancel)
    by_cases hcs : c s = 0
    · have hbs : B s ≠ 0 := fun h => hs (by simp [c', hcs, h])
      have hce : c e ≠ 0 := fun h => hs (by simp [c', a, hcs, h])
      obtain ⟨hsub, hcard⟩ := bd_unit_support hbs
      have hecard := (hc e hce).2
      have hscard : s.card = e.card := by omega
      exact ⟨hfacets s hsub hscard hse, hscard.trans hecard⟩
    · obtain ⟨hmem, hdim⟩ := hc s hcs
      rcases Finset.mem_insert.mp hmem with h | h
      · exact (hcs (h ▸ hcf)).elim
      · exact ⟨(Finset.mem_insert.mp h).resolve_left hse, hdim⟩
  obtain ⟨d, hd, hbd⟩ := ha p c' hsupp hcycle
  refine ⟨fun s => d s + a * (if f = s then (1 : ℤ) else 0), ?_, ?_⟩
  · intro s hs
    by_cases hds : d s = 0
    · have hec : c e ≠ 0 := fun h => hs (by simp [hds, a, h])
      have hf : f = s := by
        by_contra h
        exact hs (by simp [hds, h])
      subst s
      exact ⟨Finset.mem_insert_self _ _, by rw [hfcard, (hc e hec).2]⟩
    · obtain ⟨hmem, hcard⟩ := hd _ hds
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem), hcard⟩
  · intro s
    rw [bd_add_mul, hbd]
    change c s + (-a) * B s + a * B s = c s
    ring


end OMA.R_mo_364725_R1

namespace W01MO364725.GeneralExpansion

open OMA.S_mo_364725 OMA.R_mo_364725_R1

/-- Every nonempty subface apart from the new face and its coface lies in an old facet. -/
theorem old_subface {m : ℕ} {X : Finset (Finset (Fin m))}
    {e t : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hfacets : ∀ v ∈ e, (insert u e).erase v ∈ X)
    (ht : t.Nonempty) (hsub : t ⊆ insert u e) (hne : t ≠ e) (hnf : t ≠ insert u e) :
    t ∈ X := by
  classical
  by_cases h : e ⊆ t
  · by_cases hut : u ∈ t
    · exact (hnf (Finset.Subset.antisymm hsub (Finset.insert_subset hut h))).elim
    · apply (hne _).elim
      apply Finset.Subset.antisymm _ h
      intro x hxt
      exact (Finset.mem_insert.mp (hsub hxt)).resolve_left (fun hxu => hut (hxu ▸ hxt))
  · obtain ⟨v, hve, hvt⟩ := Finset.not_subset.mp h
    apply hX.2 _ (hfacets v hve) _ ht
    intro x hxt
    exact Finset.mem_erase.mpr ⟨fun hxv => hvt (hxv ▸ hxt), hsub hxt⟩

/-- An elementary expansion in any face degree. If the missing face has at least two
vertices, the set of vertices is unchanged even when the ambient complex omits vertices. -/
theorem expand_free_pair {m n : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e) (hcard : e.card ≤ n)
    (hfacets : ∀ v ∈ e, (insert u e).erase v ∈ X) :
    let f := insert u e
    let Y := insert f (insert e X)
    X ⊂ Y ∧ e ∈ Y ∧ Y.card = X.card + 2 ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      (2 ≤ e.card → ∀ v : Fin m, {v} ∈ Y ↔ {v} ∈ X) := by
  classical
  let f := insert u e
  let Y := insert f (insert e X)
  have hfc : f.card = e.card + 1 := Finset.card_insert_of_notMem hu
  have hef : e ⊆ f := Finset.subset_insert _ _
  have hfe : f ≠ e := fun eq => hu (eq ▸ Finset.mem_insert_self u e)
  have hfx : f ∉ X := fun hf => hx (hX.2 _ hf _ he hef)
  have hsub : X ⊆ Y := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hey : e ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfy : f ∈ Y := Finset.mem_insert_self _ _
  have hsc {t : Finset (Fin m)} (ht : t.Nonempty) (htf : t ⊆ f) : t ∈ Y := by
    by_cases es : t = e
    · exact es ▸ hey
    by_cases fs : t = f
    · exact fs ▸ hfy
    exact hsub (old_subface hX hfacets ht htf es fs)
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => hx (eq ▸ hey)⟩, hey, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hf : f ∉ insert e X := by simp [hfe, hfx]
    change (insert f (insert e X)).card = X.card + 2
    rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem hx]
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Finset.insert_nonempty _ _
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact he
    exact hX.1 _ hs
  · intro s hs t ht hts
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hsc ht hts
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hsc ht (hts.trans hef)
    exact hsub (hX.2 _ hs _ ht hts)
  · obtain ⟨s, hs, hscard⟩ := hd.1
    exact ⟨s, hsub hs, hscard⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · change f.card ≤ n + 1
      omega
    rcases Finset.mem_insert.mp hs with rfl | hs
    · omega
    exact hd.2 _ hs
  · apply acyclic_free_pair hX ha he hx hu
    intro t ht hc hne
    have htpos : t.Nonempty := Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr he)
    apply old_subface hX hfacets htpos ht hne
    intro eq
    change t = f at eq
    rw [eq, hfc] at hc
    omega
  · intro htwo v
    refine ⟨?_, fun hv => hsub hv⟩
    intro hv
    rcases Finset.mem_insert.mp hv with h | hv
    · have hcardeq := congrArg Finset.card h
      change ({v} : Finset (Fin m)).card = f.card at hcardeq
      rw [Finset.card_singleton, hfc] at hcardeq
      omega
    rcases Finset.mem_insert.mp hv with h | hv
    · have hcardeq := congrArg Finset.card h
      rw [Finset.card_singleton] at hcardeq
      omega
    exact hv

/-- Adding a missing ridge reduces the missing ridge set by precisely that element.
The facet assumption is stated on cardinality-`n` subsets, for counting arguments. -/
theorem expand_missing_ridge {m n : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (hn : 2 ≤ n) (he : e.card = n) (hx : e ∉ X) (hu : u ∉ e)
    (hother : ∀ t : Finset (Fin m), t ⊆ insert u e → t.card = n → t ≠ e → t ∈ X) :
    let Y := insert (insert u e) (insert e X)
    X ⊂ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      (∀ v : Fin m, {v} ∈ Y ↔ {v} ∈ X) ∧
      Finset.univ.filter (fun t : Finset (Fin m) => t.card = n ∧ t ∉ Y) =
        (Finset.univ.filter (fun t : Finset (Fin m) => t.card = n ∧ t ∉ X)).erase e := by
  classical
  let f := insert u e
  have hfc : f.card = n + 1 := by rw [Finset.card_insert_of_notMem hu, he]
  have hepos : e.Nonempty := Finset.card_pos.mp (by omega)
  have hfacets (v : Fin m) (hv : v ∈ e) : f.erase v ∈ X := by
    apply hother _ (Finset.erase_subset _ _)
    · have hvf : v ∈ f := Finset.mem_insert_of_mem hv
      rw [Finset.card_erase_of_mem hvf, hfc]
      omega
    · have huv : u ≠ v := fun eq => hu (eq ▸ hv)
      have hum : u ∈ f.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_insert_self _ _⟩
      exact fun eq => hu (eq ▸ hum)
  obtain ⟨hsub, _, _, hy, hyd, hya, hverts⟩ :=
    expand_free_pair hX hd ha hepos hx hu he.le hfacets
  refine ⟨hsub, hy, hyd, hya, hverts (by omega), ?_⟩
  ext t
  by_cases hs : t.card = n
  · have htf : t ≠ insert u e := fun eq => by
      change t = f at eq
      rw [eq, hfc] at hs
      omega
    simp [hs, htf, not_or]
  · simp [hs]

end W01MO364725.GeneralExpansion

#print axioms W01MO364725.GeneralExpansion.old_subface
#print axioms W01MO364725.GeneralExpansion.expand_free_pair
#print axioms W01MO364725.GeneralExpansion.expand_missing_ridge
