import EarSeed
import EightDistances

namespace W402

open SimpleGraph

/-- Reversing the distinguished shortest path reverses the ordered list of
its exterior neighbors while preserving every local constraint. -/
def PathEars.reverse {V : Type*} {G : SimpleGraph V} {a b : V} {d : ℕ}
    (p : PathEars G a b d) : PathEars G b a d where
  path i := p.path (d-i)
  ear i := p.ear (d-i)
  left := by simpa only [Nat.sub_zero] using p.right
  right := by simpa only [Nat.sub_self] using p.left
  step i hi := by
    have back : d-i = d-(i+1)+1 := by omega
    rw [back]
    exact (p.step (d-(i+1)) (by omega)).symm
  distinct i hi j hj same := by
    have equal := p.distinct (d-i) (by omega) (d-j) (by omega) same
    omega
  separate i _ j _ := p.separate (d-i) (by omega) (d-j) (by omega)
  attached i _ := p.attached (d-i) (by omega)
  close i hi j hj same := by
    have both := p.close (d-i) (by omega) (d-j) (by omega) same
    omega

theorem PathEars.across_two {V : Type*} {G : SimpleGraph V} {a b : V} {d : ℕ}
    (p : PathEars G a b d) (i : ℕ) (room : i+2 ≤ d) : p.ear i ≠ p.ear (i+2) := by
  intro same
  have two := (p.close i (by omega) (i+2) room same).2
  omega

/-- A case whose marked vertices and path length have been fixed, augmented
with the positive edges of one exterior-neighbor matching. -/
abbrev SeededDistanceCase (d mask : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.dist a b = d → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) → EarSeed G a b d mask → Dyadic G

/-- Only one ordering of the two marks is needed for each positive seed. -/
theorem unoriented_seed {d mask : ℕ} (solve : SeededDistanceCase d mask)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (seed : EarSeed G a b d mask ∨ EarSeed G b a d mask) : Dyadic G := by
  rcases seed with forward | backward
  · exact solve V G a b distance cap floor ordinary atA atB near forward
  · exact solve V G b a ((SimpleGraph.dist_comm (G := G) (u := b) (v := a)).trans distance) cap floor
      (fun v vb va => ordinary v va vb) atB atA (fun c h => near c (h.elim Or.inr Or.inl)) backward

end W402
