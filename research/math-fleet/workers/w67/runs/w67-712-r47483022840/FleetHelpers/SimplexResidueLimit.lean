import FleetHelpers.SimplexResidueDensity
open Filter
open scoped Topology

namespace FleetHelpers.SimplexResidueDensity
open FleetHelpers.Erdos712

theorem polynomial {a t c : ℕ} {d : ℝ} (ht : 0<t)
    (hc : c≤((a+1)*(a+1+t).choose (a+2))%t) (hd : HasDensity (a+2) (a+1) d) :
    let r : ℝ := (a+1 : ℕ)
    let B : ℝ := (a+1+t).choose (a+2)
    B*(r*(r+1)*d^2-(r+1)*(r-1-(c:ℝ))*d-(c:ℝ)*r)+(c:ℝ)*r≤0 := by
  let r : ℝ := (a+1 : ℕ)
  let B : ℝ := (a+1+t).choose (a+2)
  let p := fun n => edgeDensity n (a+2) (a+1)
  let f := fun x : ℝ => B*(r*(r+1)*x^2-(r+1)*(r-1-(c:ℝ))*x-(c:ℝ)*r)+(c:ℝ)*r
  let U := B*((c:ℝ)+1)*(r+1)+(c:ℝ)*r
  change f d≤0
  by_contra! pos
  have cont : Continuous f := by dsimp [f]; fun_prop
  have lim : Tendsto (fun n => f (p n)) atTop (𝓝 (f d)) := (cont.tendsto d).comp hd
  have he := (tendsto_order.mp lim).1 (f d/2) (by linarith)
  obtain ⟨M,hM⟩ := exists_nat_gt (U/(f d/2))
  have threshold := (div_lt_iff₀ (by linarith : 0<f d/2)).mp hM
  obtain ⟨n,hn,large⟩ := (he.and (eventually_ge_atTop (M+a+t+1))).exists
  have ord : a+1+t≤n := by omega
  have wide : (M:ℝ)≤((n-a:ℕ):ℝ) := by exact_mod_cast (show M≤n-a by omega)
  have low := mul_le_mul_of_nonneg_right wide (show 0≤f d/2 by linarith)
  have mid := mul_le_mul_of_nonneg_left hn.le (show (0:ℝ)≤(n-a:ℕ) by positivity)
  have bound : ((n-a:ℕ):ℝ)*f (p n)≤B*((c:ℝ)+1)*(r+1)*p n-B*(c:ℝ)*r+(c:ℝ)*r :=
    finite ht ord hc
  obtain ⟨F,hu,hf,hF⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n (show a+1≤a+2 by omega)
  have sub : F⊆(Finset.univ : Finset (Fin n)).powersetCard (a+1) :=
    fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hu e he⟩
  have cap : F.card≤n.choose (a+1) := by simpa using Finset.card_le_card sub
  have den : (0:ℝ)<n.choose (a+1) := by exact_mod_cast Nat.choose_pos (by omega : a+1≤n)
  have unit : p n≤1 := by
    dsimp [p,edgeDensity]
    apply (div_le_iff₀ den).mpr
    rw [one_mul,← hF]
    exact_mod_cast cap
  have upper := mul_le_mul_of_nonneg_left unit (show 0≤B*((c:ℝ)+1)*(r+1) by dsimp [B,r]; positivity)
  have non : 0≤B*(c:ℝ)*r := by dsimp [B,r]; positivity
  dsimp only [U] at threshold
  linarith only [threshold,low,mid,bound,upper,non]

/-- Exact combinatorial obstruction in every rank r=6k+2. -/
theorem pair_residue (k : ℕ) :
    ((6*k+2)*((6*k+2+3).choose (6*k+2+1)))%3=2 := by
  have sym : (6*k+2+3).choose (6*k+2+1)=(6*k+2+3).choose 2 :=
    Nat.choose_symm_of_eq_add (by omega)
  have bi : (6*k+2+3).choose 2=(6*k+5)*(3*k+2) := by
    rw [Nat.choose_two_right]
    have h : (6*k+2+3)-1=2*(3*k+2) := by omega
    rw [h]
    have step : (6*k+2+3)*(2*(3*k+2))=((6*k+5)*(3*k+2))*2 := by ring
    rw [step]
    omega
  rw [sym,bi]
  have eq : (6*k+2)*((6*k+5)*(3*k+2))=3*(36*k^3+66*k^2+38*k+6)+2 := by ring
  rw [eq]
  omega

theorem even_rank {k : ℕ} {d : ℝ} (hd : HasDensity (6*k+3) (6*k+2) d) :
    let r : ℝ := (6*k+2 : ℕ)
    let B : ℝ := (6*k+5).choose 2
    B*(r*(r+1)*d^2-(r+1)*(r-3)*d-2*r)+2*r≤0 := by
  have res := pair_residue k
  have hc : 2≤((6*k+1+1)*(6*k+1+1+3).choose (6*k+1+2))%3 := by simpa [Nat.add_assoc] using res.ge
  have z := polynomial (a:=6*k+1) (t:=3) (c:=2) (by decide) hc (by simpa [Nat.add_assoc] using hd)
  dsimp only at z ⊢
  have sym : (6*k+1+1+3).choose (6*k+1+2)=(6*k+5).choose 2 := by
    have v : 6*k+1+1+3=6*k+5 := by omega
    rw [v]
    apply Nat.choose_symm_of_eq_add
    omega
  rw [sym] at z
  convert z using 1 <;> push_cast <;> ring

end FleetHelpers.SimplexResidueDensity
