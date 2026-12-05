import QueuePhysicalVarianceFloor

noncomputable section

open Filter
open scoped Topology

namespace WastlundQueuePhysicalMomentJet

open WastlundQueueHoldingProducts WastlundQueuePhysicalProducts WastlundQueueVarianceFloor

/-- Values and the first two ordinary derivatives, using a differentiable local slope. -/
def HasJet (f : ℂ → ℂ) (v b c : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, f 0 = v ∧ g 0 = b ∧
    (∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt f (g t) t) ∧ HasDerivAt g c 0

theorem jet_const (a : ℂ) : HasJet (fun _ => a) a 0 0 := by
  exact ⟨fun _ => 0,rfl,rfl,Filter.Eventually.of_forall (fun t => hasDerivAt_const t a),
    hasDerivAt_const 0 0⟩

theorem jet_add {f g : ℂ → ℂ} {a b c x y z : ℂ}
    (hf : HasJet f a b c) (hg : HasJet g x y z) :
    HasJet (fun t => f t+g t) (a+x) (b+y) (c+z) := by
  obtain ⟨f',hf0,hf1,hfn,hf2⟩ := hf
  obtain ⟨g',hg0,hg1,hgn,hg2⟩ := hg
  refine ⟨fun t => f' t+g' t,by simp [hf0,hg0],by simp [hf1,hg1],?_,hf2.add hg2⟩
  filter_upwards [hfn,hgn] with t ht hu
  exact ht.add hu

theorem jet_mul {f g : ℂ → ℂ} {a b c x y z : ℂ}
    (hf : HasJet f a b c) (hg : HasJet g x y z) :
    HasJet (fun t => f t*g t) (a*x) (b*x+a*y) (c*x+2*b*y+a*z) := by
  obtain ⟨f',hf0,hf1,hfn,hf2⟩ := hf
  obtain ⟨g',hg0,hg1,hgn,hg2⟩ := hg
  refine ⟨fun t => f' t*g t+f t*g' t,by simp [hf0,hg0],by simp [hf0,hf1,hg0,hg1],?_,?_⟩
  · filter_upwards [hfn,hgn] with t ht hu
    exact ht.mul hu
  · apply ((hf2.mul hgn.self_of_nhds).add (hfn.self_of_nhds.mul hg2)).congr_deriv
    simp only [hf0,hf1,hg0,hg1]
    ring

theorem holding_jet (a : ℝ) : HasJet (holding a) 1 (a:ℂ) (2*(a:ℂ)^2) := by
  have hz : holding a 0 = 1 := by simp [holding]
  have hd (t : ℂ) (h : 1-(a:ℂ)*t ≠ 0) :
      HasDerivAt (holding a) ((a:ℂ)*(holding a t*holding a t)) t := by
    have lin := (hasDerivAt_const t (1:ℂ)).sub ((hasDerivAt_id' t).const_mul (a:ℂ))
    apply (lin.inv h).congr_deriv
    dsimp [holding]
    field_simp [h]
    <;> ring
  have hn : ∀ᶠ t : ℂ in 𝓝 0, 1-(a:ℂ)*t ≠ 0 := by
    have hc : ContinuousAt (fun t : ℂ => 1-(a:ℂ)*t) 0 := by fun_prop
    exact hc.eventually_ne (by simp)
  have h0 := hd 0 (by simp)
  refine ⟨fun t => (a:ℂ)*(holding a t*holding a t),hz,by simp [hz],
    hn.mono (fun t ht => hd t ht),?_⟩
  apply ((h0.mul h0).const_mul (a:ℂ)).congr_deriv
  rw [hz]
  ring

theorem product_jet (xs : List ℝ) :
    HasJet (fun t => product t xs) 1 (xs.sum : ℂ)
      ((xs.sum^2 + squareSum xs : ℝ) : ℂ) := by
  induction xs with
  | nil => simpa [product,squareSum] using jet_const 1
  | cons a xs ih =>
    have h := jet_mul (holding_jet a) ih
    convert h using 1 <;> simp [product,squareSum] <;> push_cast <;> ring

theorem eval_jet (ps : List Atom) :
    HasJet (fun t => eval t ps) (((ps.map Atom.weight).sum : ℝ):ℂ)
      ((first ps : ℝ):ℂ) ((second ps : ℝ):ℂ) := by
  induction ps with
  | nil => simpa [eval,first,second] using jet_const 0
  | cons p ps ih =>
    have h := jet_add (jet_mul (jet_const (p.weight:ℂ)) (product_jet p.scales)) ih
    convert h using 1 <;> simp [eval,first,second] <;> push_cast <;> ring

theorem jet_derivatives {f : ℂ → ℂ} {v b c : ℂ} (h : HasJet f v b c) :
    deriv f 0 = b ∧ deriv (deriv f) 0 = c := by
  obtain ⟨g,_,hg,hn,hd⟩ := h
  have he : deriv f =ᶠ[𝓝 (0:ℂ)] g := hn.mono (fun _ ht => ht.deriv)
  exact ⟨he.self_of_nhds.trans hg,he.deriv_eq.trans hd.deriv⟩

def physical (m n k : ℕ) (u : ℂ) : ℂ :=
  WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u)

/-- Both derivatives are taken on the literal registered matching integral. -/
theorem physical_derivatives {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    deriv (physical m n k) 0 = (first (terminal m n k) : ℂ) ∧
    deriv (deriv (physical m n k)) 0 = (second (terminal m n k) : ℂ) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := lt_of_lt_of_le hk0 hm
  have hn0 : 0 < n := lt_of_lt_of_le hk0 hn
  let d : ℝ := (m:ℝ)*n/k
  have hd : 0 < d := by dsimp [d]; positivity
  have hball : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ < 1 := by
    simpa [Metric.ball] using (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1))
  have he : physical m n k =ᶠ[𝓝 (0:ℂ)] (fun u => eval u (terminal m n k)) := by
    filter_upwards [hball] with u hu
    have harg : argument m n k u = (d:ℂ)*u := by simp [argument,d]
    apply integral_eq_products hk hm hn
    change ‖argument m n k u‖ < d
    rw [harg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    simpa using mul_lt_mul_of_pos_left hu hd
  obtain ⟨h1,h2⟩ := jet_derivatives (eval_jet (terminal m n k))
  exact ⟨he.deriv_eq.trans h1,he.deriv.deriv_eq.trans h2⟩

/-- The physical variance is at least the square of the physical mean divided by 2k−1. -/
theorem registered_variance_floor {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    (deriv (physical m n k) 0).re^2 / ((2*k-1 : ℕ):ℝ)
      ≤ (deriv (deriv (physical m n k)) 0).re - (deriv (physical m n k) 0).re^2 := by
  obtain ⟨h1,h2⟩ := physical_derivatives hk hm hn
  rw [h1,h2]
  exact terminal_variance_floor (by omega) hm hn

end WastlundQueuePhysicalMomentJet
