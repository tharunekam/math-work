import FleetHelpers.SimplexBoundaryMoment
import FleetHelpers.BlowupDensity
import FleetHelpers.Density

namespace FleetHelpers.OddSimplexDensity

open FleetHelpers.Erdos712

/-- Adjacent binomial coefficients count a subset with one distinguished point. -/
theorem choose_step (n a : ℕ) : n.choose (a+1)*(a+1) = n.choose a*(n-a) := by
  simpa only [Nat.choose_succ_self_right, show a+1-a=1 by omega, Nat.choose_one_right] using
    (Nat.choose_mul (n := n) (k := a+1) (s := a) (by omega))

/-- Cancel the positive size factors in the finite physical moment inequality. -/
theorem normalize (A C K D r e q u t p : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hK : 0 < K) (hr : 0 < r) (edge : e=C*p) (scale : r*C=A*D)
    (pair : 2*u=t*K) (sample : q*(r+1)*(r+2)=C*t*K) (gap : t=D-1)
    (bound : A*(K*(e*t)+2*(e*u)) ≤ K*((r*e)*(A*D-r*e))+A*(q*(r*(r+1)))) :
    D*(r*(r+2)*p^2-(r+2)*(r-2)*p-r) ≤ 2*(r+2)*p-r := by
  subst e
  have complement : A*D-r*(C*p)=A*D*(1-p) := by
    linear_combination -p * scale
  rw [complement] at bound
  have factor : (r+2)*(K*((r*(C*p))*(A*D*(1-p)))+A*(q*(r*(r+1)))-
      A*(K*((C*p)*t)+2*((C*p)*u))) =
      (A*C*K)*(r*D*(r+2)*p*(1-p)+r*t-2*(r+2)*p*t) := by
    linear_combination A*r*sample - A*(r+2)*(C*p)*pair
  have prod : 0 ≤ (A*C*K)*(r*D*(r+2)*p*(1-p)+r*t-2*(r+2)*p*t) := by
    rw [← factor]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr bound)
  have unscaled := (mul_nonneg_iff_of_pos_left (mul_pos (mul_pos hA hC) hK)).mp prod
  rw [gap] at unscaled
  nlinarith only [unscaled]

/-- The registered extremal density satisfies a finite odd-rank inequality with
an explicit order-dependent error. -/
theorem finite {a n : ℕ} (large : a+3 ≤ n) (odd : Odd (a+1)) :
    let r : ℝ := (a+1 : ℕ)
    let p := edgeDensity n (a+2) (a+1)
    ((n-a : ℕ) : ℝ)*(r*(r+2)*p^2-(r+2)*(r-2)*p-r) ≤ 2*(r+2)*p-r := by
  obtain ⟨F,hu,hf,he⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n
    (show a+1 ≤ a+2 by omega)
  let r : ℝ := (a+1 : ℕ)
  let A : ℝ := n.choose a
  let C : ℝ := n.choose (a+1)
  let D : ℝ := (n-a : ℕ)
  let t : ℝ := (n-(a+1) : ℕ)
  let K : ℝ := (n-(a+2) : ℕ)
  let u : ℝ := (n-(a+1)).choose 2
  let q : ℝ := n.choose (a+3)
  let p := edgeDensity n (a+2) (a+1)
  have hA : 0<A := by exact_mod_cast Nat.choose_pos (by omega : a≤n)
  have hC : 0<C := by exact_mod_cast Nat.choose_pos (by omega : a+1≤n)
  have hK : 0<K := by exact_mod_cast (show 0<n-(a+2) by omega)
  have hr : 0<r := by exact_mod_cast (show 0<a+1 by omega)
  have edge : (F.card : ℝ)=C*p := by
    dsimp [p,edgeDensity,C]
    rw [he]
    field_simp [show (n.choose (a+1) : ℝ) ≠ 0 from hC.ne']
  have scale : r*C=A*D := by
    dsimp [r,C,A,D]
    rw [mul_comm]
    exact_mod_cast choose_step n a
  have pair : 2*u=t*K := by
    have z := choose_step (n-(a+1)) 1
    rw [Nat.choose_one_right,show n-(a+1)-1=n-(a+2) by omega] at z
    dsimp [u,t,K]
    rw [mul_comm]
    exact_mod_cast z
  have first : (n.choose (a+2) : ℝ)*(r+1)=C*t := by
    have z := choose_step n (a+1)
    dsimp [r,C,t]
    exact_mod_cast z
  have second : q*(r+2)=(n.choose (a+2) : ℝ)*K := by
    have z := choose_step n (a+2)
    dsimp [q,r,K]
    exact_mod_cast z
  have sample : q*(r+1)*(r+2)=C*t*K := by
    linear_combination (r+1)*second + K*first
  have gap : t=D-1 := by
    have z : n-(a+1)+1=n-a := by omega
    have eq : t+1=D := by exact_mod_cast z
    linarith
  have sub : (a+1)*F.card ≤ n.choose a*(n-a) := by
    have cap : F.card ≤ n.choose (a+1) := by
      have inc : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard (a+1) :=
        fun x hx => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hu x hx⟩
      simpa using Finset.card_le_card inc
    calc
      _ ≤ (a+1)*n.choose (a+1) := Nat.mul_le_mul_left _ cap
      _ = _ := by rw [mul_comm,choose_step]
  have z := SimplexBoundaryMoment.finite_odd_bound F a odd hu hf
  have bound : A*(K*((F.card : ℝ)*t)+2*((F.card : ℝ)*u)) ≤
      K*((r*(F.card : ℝ))*(A*D-r*(F.card : ℝ)))+A*(q*(r*(r+1))) := by
    have dif : A*D-r*(F.card : ℝ)=
        ((n.choose a*(n-a)-(a+1)*F.card : ℕ) : ℝ) := by
      dsimp [A,D,r]
      rw [Nat.cast_sub sub,Nat.cast_mul,Nat.cast_mul]
    rw [dif]
    dsimp [A,K,r,q,t,u]
    exact_mod_cast z
  exact normalize A C K D r F.card q u t p hA hC hK hr edge scale pair sample gap bound

end FleetHelpers.OddSimplexDensity
