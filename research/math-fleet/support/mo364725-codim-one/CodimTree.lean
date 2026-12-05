import RelativeChains

/-!
# Integral cycles and omitted ridges of an acyclic finite complex

This uses the oriented boundary and reduced integral chains of the registered
MO-364725 statement. W01's spanning-tree observation and the W112 reductions
supply the mathematical context.
-/

namespace W112.CodimTree

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains

variable {m p : ℕ}

def retained (X Q : Family m) (p : ℕ) : Family m :=
  X.filter fun s => s.card ≤ p+2 ∧ s ∉ Q

def OmittedIso (X Q : Family m) (p : ℕ) : Prop :=
  ∀ f : Face m → ℤ, ∃! u : Face m → ℤ, IsChain X (p+2) u ∧
    ∀ r ∈ Q, bd u r = f r

private theorem mono {X Y : Family m} {k : ℕ} {u : Face m → ℤ}
    (sub : X ⊆ Y) (hu : IsChain X k u) : IsChain Y k u :=
  fun r hr => ⟨sub (hu r hr).1, (hu r hr).2⟩

private theorem difference {X : Family m} {k : ℕ} {a b : Face m → ℤ}
    (ha : IsChain X k a) (hb : IsChain X k b) :
    IsChain X k (fun r => a r + (-1) * b r) := by
  intro r hr
  by_cases hz : a r = 0
  · exact hb r (fun h => hr (by simp [hz, h]))
  · exact ha r hz

private theorem zeroChain (X : Family m) (k : ℕ) :
    IsChain X k (fun _ => (0 : ℤ)) := fun _ h => (h rfl).elim

private theorem zeroBd (s : Face m) : bd (fun _ => (0 : ℤ)) s = 0 := by
  simp [bd]

private theorem cycle_zero_above {X : Family m} {k : ℕ}
    (cap : ∀ r ∈ X, r.card ≤ k+1) (ac : Acyclic X) {u : Face m → ℤ}
    (hu : IsChain X k u) (hz : ∀ s, bd u s = 0) : ∀ s, u s = 0 := by
  obtain ⟨v, hv, fill⟩ := ac k u hu hz
  have vanish : v = fun _ => (0 : ℤ) := by
    funext t
    by_contra hn
    obtain ⟨hm, hg⟩ := hv t hn
    have ht := cap t hm
    omega
  intro t
  rw [← fill, vanish, zeroBd]

/-- The old physical top boundaries are an integral basis of the ridge cycle
lattice. The coefficients are actual chains on those top simplices. -/
theorem unique_top_filling {X : Family m} (dimX : HasDim X (p+2))
    (acX : Acyclic X) {z : Face m → ℤ} (hz : IsChain X (p+1) z)
    (closed : ∀ s, bd z s = 0) :
    ∃! u : Face m → ℤ, IsChain X (p+2) u ∧ ∀ r, bd u r = z r := by
  obtain ⟨u, hu, fill⟩ := acX (p+1) z hz closed
  refine ⟨u, ⟨hu, fill⟩, ?_⟩
  rintro v ⟨hv, fv⟩
  have eq := cycle_zero_above dimX.2 acX (difference hv hu) (fun s => by
    rw [bd_add_mul, fv, fill]
    ring)
  funext r
  have h := eq r
  linarith

private theorem retained_sub {X Q : Family m} : retained X Q p ⊆ X := Finset.filter_subset _ _

private theorem cap_retained {X Q : Family m} {r : Face m} (hr : r ∈ retained X Q p) :
    r.card ≤ p+2 := (Finset.mem_filter.mp hr).2.1

private theorem lower_mem {X Q : Family m} (qdeg : ∀ r ∈ Q, r.card = p+2)
    {r : Face m} (hx : r ∈ X) (small : r.card < p+2) : r ∈ retained X Q p := by
  refine Finset.mem_filter.mpr ⟨hx, small.le, ?_⟩
  intro hq
  have he := qdeg r hq
  omega

theorem retained_complex {X Q : Family m} (hX : IsComplex X)
    (qdeg : ∀ r ∈ Q, r.card = p+2) : IsComplex (retained X Q p) := by
  constructor
  · intro s hs
    exact hX.1 s (retained_sub hs)
  · intro s hs t ht hts
    by_cases he : t = s
    · exact he ▸ hs
    · have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hts, he⟩)
      exact lower_mem qdeg (hX.2 s (retained_sub hs) t ht hts)
        (lt_of_lt_of_le lt (cap_retained hs))

private theorem absent_zero {X Q : Family m} {k : ℕ} {v : Face m → ℤ}
    (hv : IsChain (retained X Q p) k v) {r : Face m} (hr : r ∈ Q) : v r = 0 := by
  by_contra nz
  exact (Finset.mem_filter.mp (hv r nz).1).2.2 hr

private theorem retained_ridge_chain {X Q : Family m} {z : Face m → ℤ}
    (hz : IsChain X (p+1) z) (off : ∀ r ∈ Q, z r = 0) :
    IsChain (retained X Q p) (p+1) z := by
  intro r hr
  obtain ⟨hx, hg⟩ := hz r hr
  exact ⟨Finset.mem_filter.mpr ⟨hx, hg.le, fun hq => hr (off r hq)⟩, hg⟩

private theorem kernel_trivial {X Q : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+2)) (acX : Acyclic X) (tree : Acyclic (retained X Q p))
    {u : Face m → ℤ} (hu : IsChain X (p+2) u) (off : ∀ r ∈ Q, bd u r = 0) :
    ∀ r, u r = 0 := by
  have b := retained_ridge_chain (boundary_is_chain hX hu) off
  have bz := cycle_zero_above (fun _ hr => cap_retained hr) tree b (bd_bd u)
  exact cycle_zero_above dimX.2 acX hu bz

theorem omitted_iso_of_acyclic {X Q : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+2)) (acX : Acyclic X)
    (hq : ∀ r ∈ Q, r ∈ X ∧ r.card = p+2) (tree : Acyclic (retained X Q p)) :
    OmittedIso X Q p := by
  classical
  intro f
  let c (t : Face m) : ℤ := if t ∈ Q then f t else 0
  have hc : IsChain X (p+1) c := by
    intro r nz
    by_cases hr : r ∈ Q
    · exact hq r hr
    · exact (nz (by simp [c, hr])).elim
  have byX := boundary_is_chain hX hc
  have byT : IsChain (retained X Q p) p (bd c) := by
    intro r nz
    obtain ⟨hx, hg⟩ := byX r nz
    exact ⟨lower_mem (fun t ht => (hq t ht).2) hx (by omega), hg⟩
  obtain ⟨v, hv, fill⟩ := tree p (bd c) byT (bd_bd c)
  have dc := difference hc (mono retained_sub hv)
  have dz (s : Face m) : bd (fun t => c t + (-1) * v t) s = 0 := by
    rw [bd_add_mul, fill]
    ring
  obtain ⟨u, hu, ub⟩ := acX (p+1) _ dc dz
  have coord (r : Face m) (hr : r ∈ Q) : bd u r = f r := by
    rw [ub, absent_zero hv hr]
    simp [c, hr]
  refine ⟨u, ⟨hu, coord⟩, ?_⟩
  rintro w ⟨hw, hwc⟩
  have off (r : Face m) (hr : r ∈ Q) : bd (fun t => w t + (-1) * u t) r = 0 := by
    rw [bd_add_mul, hwc r hr, coord r hr]
    ring
  have eq := kernel_trivial hX dimX acX tree (difference hw hu) off
  funext r
  have h := eq r
  linarith

theorem acyclic_of_omitted_iso {X Q : Family m} (hX : IsComplex X)
    (acX : Acyclic X) (qdeg : ∀ r ∈ Q, r.card = p+2) (iso : OmittedIso X Q p) :
    Acyclic (retained X Q p) := by
  intro k c hc closed
  have cx := mono retained_sub hc
  by_cases small : k < p
  · obtain ⟨v, hv, fill⟩ := acX k c cx closed
    refine ⟨v, ?_, fill⟩
    intro r nz
    obtain ⟨hx, hg⟩ := hv r nz
    exact ⟨lower_mem qdeg hx (by omega), hg⟩
  by_cases penult : k = p
  · subst k
    obtain ⟨v, hv, fill⟩ := acX p c cx closed
    obtain ⟨u, ⟨hu, coords⟩, _⟩ := iso v
    have d := difference hv (boundary_is_chain hX hu)
    refine ⟨fun t => v t + (-1) * bd u t, retained_ridge_chain d ?_, ?_⟩
    · intro r hr
      rw [coords r hr]
      ring
    · intro r
      rw [bd_add_mul, fill, bd_bd]
      ring
  by_cases top : k = p+1
  · subst k
    obtain ⟨u, hu, fill⟩ := acX (p+1) c cx closed
    obtain ⟨z, _, uniq⟩ := iso (fun _ => 0)
    have uz := uniq u ⟨hu, fun r hr => (fill r).trans (absent_zero hc hr)⟩
    have zz := uniq (fun _ => 0) ⟨zeroChain X (p+2), fun r _ => zeroBd r⟩
    have ue : u = fun _ => 0 := uz.trans zz.symm
    refine ⟨fun _ => 0, zeroChain _ _, ?_⟩
    intro r
    rw [← fill, ue]
  refine ⟨fun _ => 0, zeroChain _ _, ?_⟩
  intro r
  rw [zeroBd]
  by_contra h
  obtain ⟨hm, hg⟩ := hc r (Ne.symm h)
  have hb := cap_retained hm
  omega

/-- The actual truncated subcomplex, retaining every lower face and omitting
exactly Q among the old ridges, is acyclic exactly when the physical signed top
boundary is an integral isomorphism onto the coordinates indexed by Q. -/
theorem acyclic_iff_omitted_boundary_bijective {X Q : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+2)) (acX : Acyclic X)
    (hq : ∀ r ∈ Q, r ∈ X ∧ r.card = p+2) :
    Acyclic (retained X Q p) ↔ OmittedIso X Q p :=
  ⟨omitted_iso_of_acyclic hX dimX acX hq,
    acyclic_of_omitted_iso hX acX (fun r hr => (hq r hr).2)⟩

/-- Acyclicity of the retained skeleton forces its exact dimension, since the
nonzero boundary of an old ridge must have a filling in the retained family. -/
theorem retained_hasDim {X Q : Family m} (hX : IsComplex X) (dimX : HasDim X (p+2))
    (qdeg : ∀ r ∈ Q, r.card = p+2) (tree : Acyclic (retained X Q p)) :
    HasDim (retained X Q p) (p+1) := by
  classical
  refine ⟨?_, fun _ hr => cap_retained hr⟩
  obtain ⟨top, htop, hsize⟩ := dimX.1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < top.card by omega)
  let r := top.erase a
  have hrsize : r.card = p+2 := by
    change (top.erase a).card = p+2
    rw [Finset.card_erase_of_mem ha, hsize]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < r.card by omega)
  have hrX := hX.2 top htop r ⟨v, hv⟩ (Finset.erase_subset a top)
  let unit : Face m → ℤ := fun s => if r = s then 1 else 0
  have hb : IsChain (retained X Q p) p (bd unit) := by
    intro t ht
    obtain ⟨hsub, hd⟩ := bd_unit_support ht
    have deg : t.card = p+1 := by omega
    have tx := hX.2 r hrX t (Finset.card_pos.mp (by omega)) hsub
    exact ⟨lower_mem qdeg tx (by omega), deg⟩
  obtain ⟨w, hw, fill⟩ := tree p (bd unit) hb (bd_bd unit)
  have nonzero : ∃ t, w t ≠ 0 := by
    by_contra hn
    have zero : w = fun _ => (0 : ℤ) := by
      funext t
      by_contra ht
      exact hn ⟨t, ht⟩
    have hz := fill (r.erase v)
    rw [zero, zeroBd] at hz
    have sign := bd_unit_insert (r.erase v) (u := v) (by simp)
    rw [Finset.insert_erase hv] at sign
    exact sign_ne_zero r v (sign.symm.trans hz.symm)
  obtain ⟨s, hs⟩ := nonzero
  exact ⟨s, hw s hs⟩

/-- This states both the integral criterion and the geometric spanning
subcomplex conclusions at the exact preceding dimension. -/
theorem integral_spanning_tree_iff {X Q : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+2)) (acX : Acyclic X)
    (hq : ∀ r ∈ Q, r ∈ X ∧ r.card = p+2) :
    (retained X Q p ⊆ X ∧ IsComplex (retained X Q p) ∧
      HasDim (retained X Q p) (p+1) ∧ Acyclic (retained X Q p) ∧
      ∀ r ∈ X, r.card ≤ p+1 → r ∈ retained X Q p) ↔ OmittedIso X Q p := by
  have qdeg := fun r hr => (hq r hr).2
  constructor
  · rintro ⟨_, _, _, tree, _⟩
    exact omitted_iso_of_acyclic hX dimX acX hq tree
  · intro iso
    have tree := acyclic_of_omitted_iso hX acX qdeg iso
    exact ⟨retained_sub, retained_complex hX qdeg, retained_hasDim hX dimX qdeg tree, tree,
      fun _ hx hg => lower_mem qdeg hx (by omega)⟩

end W112.CodimTree
