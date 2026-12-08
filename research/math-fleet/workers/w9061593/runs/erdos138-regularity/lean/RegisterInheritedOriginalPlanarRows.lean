import PositiveInheritedOriginalAffineRows
import BoundedInheritedPlanarStep
import RegisteredPositiveOriginalPlanarStage

open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A variable-stride rectangle takes its two ordinary starting points
to a single actual base and one common physical step. Both coordinates
and every mark can therefore be used by the registered planar stage. -/
theorem inherited_original_planar_coordinates {p H W : ℕ} [Fact p.Prime]
    (x₀ y₀ q : ZMod p) (P : OrdinaryAPPartition H) (u : P.Label)
    (V : OrdinaryAPPartition W) (w : V.Label) (same : V.stride w=P.stride u) :
    let x (j : Fin (P.length u)) := x₀+(P.index ⟨u,j⟩).val • q
    let y (k : Fin (V.length w)) := y₀+(V.index ⟨w,k⟩).val • q
    let a : Fin 2 → ZMod p := ![x₀+P.start u • q,y₀+V.start w • q]
    let d := q*(P.stride u:ZMod p)
    ∀ j k, (![x j,y k] : Fin 2 → ZMod p)=
      ![a 0+d*(j.val:ZMod p),a 1+d*(k.val:ZMod p)] := by
  intro x y a d j k
  have hx : x j=a 0+d*(j.val:ZMod p) := by
    change x₀+(P.index ⟨u,j⟩).val • q=(x₀+P.start u • q)+(q*(P.stride u:ZMod p))*(j.val:ZMod p)
    rw [P.value u j]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
    ring
  have hy : y k=a 1+d*(k.val:ZMod p) := by
    change y₀+(V.index ⟨w,k⟩).val • q=(y₀+V.start w • q)+(q*(P.stride u:ZMod p))*(k.val:ZMod p)
    rw [V.value w k,same]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
    ring
  rw [hx,hy]

/-- Register a positive inherited rectangle using its actual marked
affine rows and the original horizontal Freiman law. The registered
model evaluates the very same physical grid as its parent package. -/
theorem register_inherited_original_planar_rows {p l H W B : ℕ} [Fact p.Prime] [Fact l.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (x₀ y₀ q : ZMod p) (P : OrdinaryAPPartition H) (u : P.Label)
    (V : OrdinaryAPPartition W) (w : V.Label) (same : V.stride w=P.stride u)
    [Nonempty (Fin (V.length w))]
    (marks : Finset (Fin (P.length u) × Fin (V.length w))) {δ η : ℝ}
    (qNext : q*(P.stride u:ZMod p)≠0)
    (drift : 48*((q*(P.stride u:ZMod p)).val*P.length u)≤p)
    (height : V.length w≤p) (fits : P.length u≤l) (wrap : 6*(P.length u-1)<l)
    (h T t : ℕ) (tp : 0<t) (budget : V.length w*V.length w*t≤h*(h-1)*T)
    (dp : 0<δ) (ep : 0<η) (pairMass : η*(l:ℝ)*V.length w≤(t:ℝ))
    (mass : δ*((P.length u*V.length w:ℕ):ℝ)≤marks.card) (host : l≤24*P.length u)
    (loss : ((P.length u*(h-1)+T:ℕ):ℝ)≤δ*((P.length u*V.length w:ℕ):ℝ)/4)
    (r C : ℕ) (rp : 1≤r) (power : 1≤η*(4:ℝ)^r) (cp : 0<C) (cap : (4*C)^2≤l)
    (cost : 192≤δ*C) (vfit : l≤C*V.length w) (hfit : l≤C*P.length u) :
    let x (j : Fin (P.length u)) := x₀+(P.index ⟨u,j⟩).val • q
    let y (k : Fin (V.length w)) := y₀+(V.index ⟨w,k⟩).val • q
    let T₀ := uniformFreimanRank η r
    let N := P.length u*V.length w/t
    let R := max 1 ((N:ℝ)*(T₀:ℝ))
    let ρ := min 1 (η/(8*max 1 (T₀:ℝ)))
    (∀ z ∈ marks, (![x z.1,y z.2] : Fin 2 → ZMod p) ∈ A) →
    (∀ a, IsAddFreimanHom 6 {z : ZMod p | (![z,a] : Fin 2 → ZMod p) ∈ A} Set.univ
      (fun z => ξ ![z,a])) →
    (∀ j, ∃ a b : ZMod p, ∀ k, (j,k) ∈ marks → ξ ![x j,y k]=a+k.val • b) →
    64*R*Real.log (64/ρ)≤Real.log (l:ℝ) →
    2*(B:ℝ)≤Real.exp (Real.log (l:ℝ)/(64*R)) →
    ∃ Γ : OriginalChartCertificate p 2 B A ξ (δ/192), Γ.cellCount=1 ∧ Γ.alternatives≤N := by
  classical
  intro x y T₀ N R ρ onMarks horiz rows room target
  let base : Fin 2 → ZMod p := ![x₀+P.start u • q,y₀+V.start w • q]
  let d := q*(P.stride u:ZMod p)
  have coordinate := inherited_original_planar_coordinates x₀ y₀ q P u V w same
  apply registered_positive_original_planar_stage A ξ base d qNext drift marks height fits wrap
    h T t tp budget dp ep pairMass mass host loss r C rp power cp cap cost vfit hfit
  · intro z hz
    exact (coordinate z.1 z.2) ▸ onMarks z hz
  · exact horiz
  · intro j
    obtain ⟨a,b,onRow⟩ := rows j
    refine ⟨a,b,?_⟩
    intro k hk
    have actual := onRow k hk
    rw [coordinate j k] at actual
    simpa only [nsmul_eq_mul] using actual
  · exact room
  · exact target

end E138Regularity.PhysicalProbeSampling
