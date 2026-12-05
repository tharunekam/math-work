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

end W112.CodimTree
