import FleetHelpers.ThirdSimplexWeight
import FleetHelpers.Density

namespace FleetHelpers.ThirdSimplexDensity

open Filter FleetHelpers.Erdos712
open scoped Topology

def leading (r p : ℝ) :=
  (r+1)*((r+2)*(r+3))*(r*p^2-(r-2)*p)-r*((r+1)*(r+3)-2)

def error (r p : ℝ) :=
  2*((r+2)*(r+3))*(r+1)*p-r*((r+1)*(r+3)-2)

theorem normalize (r A C D t V E p : ℝ) (rank : 0<r) (ha : 0<A) (hc : 0<C)
    (edge : E=C*p) (scale : r*C=A*D) (layer : V*(r+1)=C*t) (gap : t=D-1)
    (bound : A*(V*(r*(r+5))+2*(((r+2)*(r+3))*(E*t))) ≤
      ((r+2)*(r+3))*((r*E)*(A*D-r*E)+A*(V*r))) :
    D*leading r p ≤ error r p := by
  let Z := (r+2)*(r+3)
  let g := r*((r+1)*(r+3)-2)
  subst E
  have comp : A*D-r*(C*p)=A*D*(1-p) := by linear_combination -p * scale
  rw [comp] at bound
  change A*(V*(r*(r+5))+2*(Z*(C*p*t))) ≤ Z*((r*(C*p))*(A*D*(1-p))+A*(V*r)) at bound
  have factor : (r+1)*(Z*((r*(C*p))*(A*D*(1-p))+A*(V*r))-A*(V*(r*(r+5))+2*(Z*(C*p*t)))) =
      A*C*((r+1)*Z*r*D*p*(1-p)+g*t-2*Z*(r+1)*p*t) := by
    dsimp [Z,g]
    linear_combination A*(r*((r+1)*(r+3)-2))*layer
  have pos : 0≤A*C*((r+1)*Z*r*D*p*(1-p)+g*t-2*Z*(r+1)*p*t) := by
    rw [← factor]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr bound)
  have out := (mul_nonneg_iff_of_pos_left (mul_pos ha hc)).mp pos
  rw [gap] at out
  dsimp [Z,g] at out
  unfold leading error
  nlinarith only [out]

theorem finite {a n : ℕ} (order : a+4≤n) (rank : (a+1)%6=1) (large : 7≤a+1) :
    let r : ℝ := (a+1 : ℕ)
    let p := edgeDensity n (a+2) (a+1)
    ((n-a : ℕ) : ℝ)*leading r p≤error r p := by
  let r : ℝ := (a+1 : ℕ)
  let A : ℝ := n.choose a
  let C : ℝ := n.choose (a+1)
  let V : ℝ := n.choose (a+2)
  let D : ℝ := (n-a : ℕ)
  let t : ℝ := (n-(a+1) : ℕ)
  let p := edgeDensity n (a+2) (a+1)
  obtain ⟨F,hu,hf,he⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n (show a+1≤a+2 by omega)
  have hA : 0<A := by exact_mod_cast Nat.choose_pos (by omega : a≤n)
  have hC : 0<C := by exact_mod_cast Nat.choose_pos (by omega : a+1≤n)
  have hr : 0<r := by exact_mod_cast (show 0<a+1 by omega)
  have edge : (F.card : ℝ)=C*p := by
    dsimp [p,edgeDensity,C]
    rw [he]
    field_simp [show (n.choose (a+1) : ℝ)≠0 from hC.ne']
  have scale : r*C=A*D := by
    dsimp [r,C,A,D]
    rw [mul_comm]
    exact_mod_cast OddSimplexDensity.choose_step n a
  have layer : V*(r+1)=C*t := by
    dsimp [V,r,C,t]
    exact_mod_cast OddSimplexDensity.choose_step n (a+1)
  have delta : n-(a+1)+1=n-a := by omega
  have gap : t=D-1 := by
    have h : t+1=D := by exact_mod_cast delta
    linarith
  have subF : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard (a+1) :=
    fun x hx => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hu x hx⟩
  have cap : F.card≤n.choose (a+1) := by simpa using Finset.card_le_card subF
  have sub : (a+1)*F.card≤n.choose a*(n-a) := calc
    _ ≤ (a+1)*n.choose (a+1) := Nat.mul_le_mul_left _ cap
    _ = _ := by rw [mul_comm,OddSimplexDensity.choose_step]
  have dif : A*D-r*(F.card : ℝ)=((n.choose a*(n-a)-(a+1)*F.card : ℕ) : ℝ) := by
    dsimp [A,D,r]
    rw [Nat.cast_sub sub,Nat.cast_mul,Nat.cast_mul]
  apply normalize r A C D t V F.card p hr hA hC edge scale layer gap
  rw [dif]
  dsimp [A,V,r,t]
  exact_mod_cast ThirdSimplexMoment.combined F a rank large order hu hf

/-- A continuous polynomial with order-linear scaling and bounded limiting
right side cannot have a positive value at the limit. -/
theorem error_vanishes {p : ℕ → ℝ} {d : ℝ} (hd : Tendsto p atTop (𝓝 d))
    (f g : ℝ→ℝ) (fc : Continuous f) (gc : Continuous g) (a m : ℕ)
    (b : ∀ n, m≤n → ((n-a : ℕ) : ℝ)*f (p n)≤g (p n)) : f d≤0 := by
  by_contra! pos
  obtain ⟨k,hk⟩ := exists_nat_gt ((g d+1)/(f d/2))
  have lim := (div_lt_iff₀ (by linarith : 0<f d/2)).mp hk
  have fe := (tendsto_order.mp ((fc.tendsto d).comp hd)).1 (f d/2) (by linarith)
  have ge := (tendsto_order.mp ((gc.tendsto d).comp hd)).2 (g d+1) (by linarith)
  obtain ⟨n,hn,up,big⟩ := (fe.and (ge.and (eventually_ge_atTop (k+a+m)))).exists
  have wide : (k : ℝ)≤((n-a : ℕ) : ℝ) := by exact_mod_cast (show k≤n-a by omega)
  have l := mul_le_mul_of_nonneg_right wide (show 0≤f d/2 by linarith)
  have h := mul_le_mul_of_nonneg_left hn.le (show (0:ℝ)≤(n-a:ℕ) by positivity)
  linarith only [lim,l,h,b n (by omega),up]

theorem registered_bound {r : ℕ} {d : ℝ} (rank : r%6=1) (large : 7≤r)
    (hd : HasDensity (r+1) r d) :
    let R : ℝ := r
    R*(R+2)*d^2 ≤ (R+2)*(R-2)*d+R-2*R/((R+1)*(R+3)) := by
  cases r with
  | zero => omega
  | succ a =>
    let R : ℝ := (a+1 : ℕ)
    have h : leading R d ≤ 0 := error_vanishes hd (leading R) (error R)
      (by unfold leading; fun_prop) (by unfold error; fun_prop) a (a+4)
      (fun n hn => finite hn rank large)
    have den : 0<(R+1)*(R+3) := by dsimp [R]; positivity
    change R*(R+2)*d^2 ≤ (R+2)*(R-2)*d+R-2*R/((R+1)*(R+3))
    have eq : (2*R/((R+1)*(R+3)))*((R+1)*(R+3))=2*R := by field_simp
    by_contra! bad
    have strict := mul_pos den (sub_pos.mpr bad)
    unfold leading at h
    nlinarith only [strict,h,eq]

end FleetHelpers.ThirdSimplexDensity
