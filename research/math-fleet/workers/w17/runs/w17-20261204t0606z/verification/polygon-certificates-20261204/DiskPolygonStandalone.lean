import Mathlib

namespace VegaSparseHalfCertificate

/-- A subconvex combination of two points in the squared-radius 2/25 disk
stays in that disk. The unused coefficient belongs to the origin. -/
theorem triangle_norm_le
    (x₁ y₁ x₂ y₂ lam mu : ℝ)
    (h₁ : x₁^2 + y₁^2 ≤ (2 : ℝ)/25)
    (h₂ : x₂^2 + y₂^2 ≤ (2 : ℝ)/25)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hsum : lam+mu ≤ 1) :
    (lam*x₁+mu*x₂)^2 + (lam*y₁+mu*y₂)^2 ≤ (2 : ℝ)/25 := by
  have hrem : 0 ≤ 1-lam-mu := by linarith only [hsum]
  have hid :
      lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) -
        ((lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2) =
      lam*mu*((x₁-x₂)^2+(y₁-y₂)^2) +
        lam*(1-lam-mu)*(x₁^2+y₁^2) +
        mu*(1-lam-mu)*(x₂^2+y₂^2) := by ring
  have hnonneg :
      0 ≤ lam*mu*((x₁-x₂)^2+(y₁-y₂)^2) +
        lam*(1-lam-mu)*(x₁^2+y₁^2) +
        mu*(1-lam-mu)*(x₂^2+y₂^2) := by positivity
  have hjensen :
      (lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2 ≤
        lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) := by
    apply sub_nonneg.mp
    rw [hid]
    exact hnonneg
  calc
    (lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2 ≤
        lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) := hjensen
    _ ≤ lam*((2 : ℝ)/25)+mu*((2 : ℝ)/25) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hlam)
        (mul_le_mul_of_nonneg_left h₂ hmu)
    _ ≤ (2 : ℝ)/25 := by linarith only [hsum]

/-- Three linear inequalities describe the triangle spanned by two
positively oriented endpoint vectors and the origin. -/
theorem triangle_norm_le_of_linear
    (x₁ y₁ x₂ y₂ u v : ℝ)
    (hdet : 0 < x₁*y₂-x₂*y₁)
    (h₁ : x₁^2+y₁^2 ≤ (2 : ℝ)/25)
    (h₂ : x₂^2+y₂^2 ≤ (2 : ℝ)/25)
    (hleft : 0 ≤ u*y₂-v*x₂)
    (hright : 0 ≤ v*x₁-u*y₁)
    (hfacet : (y₂-y₁)*u+(x₁-x₂)*v ≤ x₁*y₂-x₂*y₁) :
    u^2+v^2 ≤ (2 : ℝ)/25 := by
  let lam : ℝ := (u*y₂-v*x₂)/(x₁*y₂-x₂*y₁)
  let mu : ℝ := (v*x₁-u*y₁)/(x₁*y₂-x₂*y₁)
  have hlam : 0 ≤ lam := div_nonneg hleft (le_of_lt hdet)
  have hmu : 0 ≤ mu := div_nonneg hright (le_of_lt hdet)
  have hsum : lam+mu ≤ 1 := by
    dsimp only [lam, mu]
    rw [← add_div]
    apply (div_le_iff₀ hdet).mpr
    nlinarith only [hfacet]
  have hlamdet : lam*(x₁*y₂-x₂*y₁) = u*y₂-v*x₂ :=
    div_mul_cancel₀ _ (ne_of_gt hdet)
  have hmudet : mu*(x₁*y₂-x₂*y₁) = v*x₁-u*y₁ :=
    div_mul_cancel₀ _ (ne_of_gt hdet)
  have hu : lam*x₁+mu*x₂ = u := by
    apply mul_right_cancel₀ (ne_of_gt hdet)
    calc
      (lam*x₁+mu*x₂)*(x₁*y₂-x₂*y₁) =
          (lam*(x₁*y₂-x₂*y₁))*x₁+(mu*(x₁*y₂-x₂*y₁))*x₂ := by ring
      _ = (u*y₂-v*x₂)*x₁+(v*x₁-u*y₁)*x₂ := by rw [hlamdet, hmudet]
      _ = u*(x₁*y₂-x₂*y₁) := by ring
  have hv : lam*y₁+mu*y₂ = v := by
    apply mul_right_cancel₀ (ne_of_gt hdet)
    calc
      (lam*y₁+mu*y₂)*(x₁*y₂-x₂*y₁) =
          (lam*(x₁*y₂-x₂*y₁))*y₁+(mu*(x₁*y₂-x₂*y₁))*y₂ := by ring
      _ = (u*y₂-v*x₂)*y₁+(v*x₁-u*y₁)*y₂ := by rw [hlamdet, hmudet]
      _ = v*(x₁*y₂-x₂*y₁) := by ring
  have h := triangle_norm_le x₁ y₁ x₂ y₂ lam mu h₁ h₂ hlam hmu hsum
  simpa only [hu, hv] using h

/-- A finite sequence starting nonnegative and ending nonpositive has an
adjacent weak sign transition. No monotonicity is required. -/
theorem exists_adjacent_sign_change (f : ℕ → ℝ) :
    ∀ n : ℕ, 0 ≤ f 0 → f (n+1) ≤ 0 →
      ∃ k : ℕ, k ≤ n ∧ 0 ≤ f k ∧ f (k+1) ≤ 0 := by
  intro n
  induction n with
  | zero =>
      intro hstart hend
      exact ⟨0, le_rfl, hstart, hend⟩
  | succ n ih =>
      intro hstart hend
      by_cases hmid : f (n+1) ≤ 0
      · obtain ⟨k, hk, hkpos, hknext⟩ := ih hstart hmid
        exact ⟨k, Nat.le_trans hk (Nat.le_succ n), hkpos, hknext⟩
      · exact ⟨n+1, le_rfl, le_of_lt (lt_of_not_ge hmid), hend⟩

/-- An exact rational inscribed polygon certificate. The vertex list starts
on the nonnegative horizontal axis and ends on the nonnegative vertical axis.
Only consecutive determinants and endpoint norm bounds are required. -/
theorem polygon_norm_le
    (p q : ℕ → ℝ) (n : ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpfirst : 0 ≤ p 0) (hqfirst : q 0 = 0)
    (hplast : p (n+1) = 0) (hqlast : 0 ≤ q (n+1))
    (hnorm : ∀ k : ℕ, k ≤ n+1 → (p k)^2+(q k)^2 ≤ (2 : ℝ)/25)
    (hdet : ∀ k : ℕ, k ≤ n →
      0 < p k*q (k+1)-p (k+1)*q k)
    (hfacet : ∀ k : ℕ, k ≤ n →
      (q (k+1)-q k)*u+(p k-p (k+1))*v ≤
        p k*q (k+1)-p (k+1)*q k) :
    u^2+v^2 ≤ (2 : ℝ)/25 := by
  let f : ℕ → ℝ := fun k => v*p k-u*q k
  have hstart : 0 ≤ f 0 := by
    dsimp only [f]
    rw [hqfirst]
    simp only [mul_zero, sub_zero]
    exact mul_nonneg hv hpfirst
  have hend : f (n+1) ≤ 0 := by
    dsimp only [f]
    rw [hplast]
    simp only [mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hu hqlast)
  obtain ⟨k, hk, hkpos, hknext⟩ :=
    exists_adjacent_sign_change f n hstart hend
  apply triangle_norm_le_of_linear (p k) (q k) (p (k+1)) (q (k+1)) u v
    (hdet k hk)
    (hnorm k (Nat.le_trans hk (Nat.le_succ n)))
    (hnorm (k+1) (Nat.add_le_add_right hk 1))
  · change v*p (k+1)-u*q (k+1) ≤ 0 at hknext
    linarith only [hknext]
  · exact hkpos
  · exact hfacet k hk

/-- AM--GM converts the endpoint-pair disk bound to the two-component
ordered energy bound. No sign assumptions are needed for this algebra step. -/
theorem two_component_cost_le_of_pair_norm
    (a b c r : ℝ)
    (hnorm : (a+b)^2+(c+r)^2 ≤ (2 : ℝ)/25) :
    2*a*b+2*c*r ≤ (1 : ℝ)/25 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (c-r)]

/-- Direct cost interface for a supplied polygon and linear facet guards. -/
theorem two_component_cost_le_polygon
    (p q : ℕ → ℝ) (n : ℕ) (a b c r : ℝ)
    (hab : 0 ≤ a+b) (hcr : 0 ≤ c+r)
    (hpfirst : 0 ≤ p 0) (hqfirst : q 0 = 0)
    (hplast : p (n+1) = 0) (hqlast : 0 ≤ q (n+1))
    (hnorm : ∀ k : ℕ, k ≤ n+1 → (p k)^2+(q k)^2 ≤ (2 : ℝ)/25)
    (hdet : ∀ k : ℕ, k ≤ n →
      0 < p k*q (k+1)-p (k+1)*q k)
    (hfacet : ∀ k : ℕ, k ≤ n →
      (q (k+1)-q k)*(a+b)+(p k-p (k+1))*(c+r) ≤
        p k*q (k+1)-p (k+1)*q k) :
    2*a*b+2*c*r ≤ (1 : ℝ)/25 := by
  apply two_component_cost_le_of_pair_norm
  exact polygon_norm_le p q n (a+b) (c+r) hab hcr
    hpfirst hqfirst hplast hqlast hnorm hdet hfacet

end VegaSparseHalfCertificate

namespace VegaSparseHalfCertificate

namespace Disk8

/-- Rational circle vertices, radius 7071/25000, at parameters k/8. -/
noncomputable def p : ℕ → ℝ
  | 0 => (7071 : ℝ) / 25000
  | 1 => (445473 : ℝ) / 1625000
  | 2 => (21213 : ℝ) / 85000
  | 3 => (77781 : ℝ) / 365000
  | 4 => (21213 : ℝ) / 125000
  | 5 => (275769 : ℝ) / 2225000
  | 6 => (49497 : ℝ) / 625000
  | 7 => (21213 : ℝ) / 565000
  | 8 => 0
  | _ => 0

noncomputable def q : ℕ → ℝ
  | 0 => 0
  | 1 => (14142 : ℝ) / 203125
  | 2 => (7071 : ℝ) / 53125
  | 3 => (42426 : ℝ) / 228125
  | 4 => (7071 : ℝ) / 31250
  | 5 => (14142 : ℝ) / 55625
  | 6 => (21213 : ℝ) / 78125
  | 7 => (98994 : ℝ) / 353125
  | 8 => (7071 : ℝ) / 25000
  | _ => 0

/-- Exact normalized integer facet coefficients. -/
def A : ℕ → ℝ
  | 0 => 25000
  | 1 => 775000
  | 2 => 145000
  | 3 => 325000
  | 4 => 275000
  | 5 => 425000
  | 6 => 275000
  | 7 => 5000
  | _ => 0

def B : ℕ → ℝ
  | 0 => 3125
  | 1 => 300000
  | 2 => 100000
  | 3 => 350000
  | 4 => 450000
  | 5 => 1100000
  | 6 => 1300000
  | 7 => 75000
  | _ => 0

def C : ℕ → ℝ
  | 0 => 7071
  | 1 => 233343
  | 2 => 49497
  | 3 => 134349
  | 4 => 148491
  | 5 => 332337
  | 6 => 374763
  | 7 => 21213
  | _ => 0

/-- Positive exact multiplier from integer facets to determinant facets. -/
noncomputable def scale : ℕ → ℝ
  | 0 => (7071 : ℝ) / 2539062500
  | 1 => (7071 : ℝ) / 86328125000
  | 2 => (7071 : ℝ) / 19390625000
  | 3 => (7071 : ℝ) / 57031250000
  | 4 => (7071 : ℝ) / 69531250000
  | 5 => (7071 : ℝ) / 173828125000
  | 6 => (7071 : ℝ) / 220703125000
  | 7 => (7071 : ℝ) / 14125000000
  | _ => 0

/-- All normalized closed half-plane guards for the 8-facet polygon. -/
def Facets (u v : ℝ) : Prop :=
  ∀ k : ℕ, k < 8 → A k*u+B k*v ≤ C k

theorem vertex_norm (k : ℕ) (hk : k ≤ 8) :
    (p k)^2+(q k)^2 ≤ (2 : ℝ)/25 := by
  interval_cases k <;> norm_num [p, q]

theorem normalization (k : ℕ) (hk : k < 8) :
    0 < scale k ∧ 0 < C k ∧
      q (k+1)-q k = scale k*A k ∧
      p k-p (k+1) = scale k*B k ∧
      p k*q (k+1)-p (k+1)*q k = scale k*C k := by
  interval_cases k <;> norm_num [p, q, A, B, C, scale]

theorem raw_facet_of_facets (u v : ℝ) (h : Facets u v)
    (k : ℕ) (hk : k ≤ 7) :
    (q (k+1)-q k)*u+(p k-p (k+1))*v ≤
      p k*q (k+1)-p (k+1)*q k := by
  have hlt : k < 8 := by omega
  rcases normalization k hlt with ⟨hs, _, hx, hy, hz⟩
  rw [hx, hy, hz]
  calc
    (scale k*A k)*u+(scale k*B k)*v =
        scale k*(A k*u+B k*v) := by ring
    _ ≤ scale k*C k := mul_le_mul_of_nonneg_left (h k hlt) (le_of_lt hs)

theorem norm_of_facets (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Facets u v) : u^2+v^2 ≤ (2 : ℝ)/25 := by
  apply polygon_norm_le p q 7 u v hu hv
  · norm_num [p]
  · norm_num [q]
  · norm_num [p]
  · norm_num [q]
  · intro k hk
    exact vertex_norm k hk
  · intro k hk
    have hlt : k < 8 := by omega
    rcases normalization k hlt with ⟨hs, hC, _, _, hz⟩
    rw [hz]
    exact mul_pos hs hC
  · exact raw_facet_of_facets u v h

end Disk8


namespace Disk32

/-- Rational circle vertices, radius 7071/25000, at parameters k/32. -/
noncomputable def p : ℕ → ℝ
  | 0 => (7071 : ℝ) / 25000
  | 1 => (7233633 : ℝ) / 25625000
  | 2 => (360621 : ℝ) / 1285000
  | 3 => (1435413 : ℝ) / 5165000
  | 4 => (445473 : ℝ) / 1625000
  | 5 => (7063929 : ℝ) / 26225000
  | 6 => (1746537 : ℝ) / 6625000
  | 7 => (275769 : ℝ) / 1073000
  | 8 => (21213 : ℝ) / 85000
  | 9 => (6667953 : ℝ) / 27625000
  | 10 => (1633401 : ℝ) / 7025000
  | 11 => (6385113 : ℝ) / 28625000
  | 12 => (77781 : ℝ) / 365000
  | 13 => (1209141 : ℝ) / 5965000
  | 14 => (1463697 : ℝ) / 7625000
  | 15 => (5649729 : ℝ) / 31225000
  | 16 => (21213 : ℝ) / 125000
  | 17 => (1039437 : ℝ) / 6565000
  | 18 => (49497 : ℝ) / 337000
  | 19 => (4688073 : ℝ) / 34625000
  | 20 => (275769 : ℝ) / 2225000
  | 21 => (4122393 : ℝ) / 36625000
  | 22 => (190917 : ℝ) / 1885000
  | 23 => (700029 : ℝ) / 7765000
  | 24 => (49497 : ℝ) / 625000
  | 25 => (2821329 : ℝ) / 41225000
  | 26 => (615177 : ℝ) / 10625000
  | 27 => (417189 : ℝ) / 8765000
  | 28 => (21213 : ℝ) / 565000
  | 29 => (1293993 : ℝ) / 46625000
  | 30 => (219201 : ℝ) / 12025000
  | 31 => (445473 : ℝ) / 49625000
  | 32 => 0
  | _ => 0

noncomputable def q : ℕ → ℝ
  | 0 => 0
  | 1 => (56568 : ℝ) / 3203125
  | 2 => (28284 : ℝ) / 803125
  | 3 => (169704 : ℝ) / 3228125
  | 4 => (14142 : ℝ) / 203125
  | 5 => (56568 : ℝ) / 655625
  | 6 => (84852 : ℝ) / 828125
  | 7 => (395976 : ℝ) / 3353125
  | 8 => (7071 : ℝ) / 53125
  | 9 => (509112 : ℝ) / 3453125
  | 10 => (28284 : ℝ) / 175625
  | 11 => (622248 : ℝ) / 3578125
  | 12 => (42426 : ℝ) / 228125
  | 13 => (735384 : ℝ) / 3728125
  | 14 => (197988 : ℝ) / 953125
  | 15 => (169704 : ℝ) / 780625
  | 16 => (7071 : ℝ) / 31250
  | 17 => (961656 : ℝ) / 4103125
  | 18 => (254556 : ℝ) / 1053125
  | 19 => (1074792 : ℝ) / 4328125
  | 20 => (14142 : ℝ) / 55625
  | 21 => (1187928 : ℝ) / 4578125
  | 22 => (311124 : ℝ) / 1178125
  | 23 => (1301064 : ℝ) / 4853125
  | 24 => (21213 : ℝ) / 78125
  | 25 => (56568 : ℝ) / 206125
  | 26 => (367692 : ℝ) / 1328125
  | 27 => (1527336 : ℝ) / 5478125
  | 28 => (98994 : ℝ) / 353125
  | 29 => (1640472 : ℝ) / 5828125
  | 30 => (84852 : ℝ) / 300625
  | 31 => (1753608 : ℝ) / 6203125
  | 32 => (7071 : ℝ) / 25000
  | _ => 0

/-- Exact normalized integer facet coefficients. -/
def A : ℕ → ℝ
  | 0 => 100000
  | 1 => 12775000
  | 2 => 2545000
  | 3 => 6325000
  | 4 => 6275000
  | 5 => 12425000
  | 6 => 12275000
  | 7 => 605000
  | 8 => 2975000
  | 9 => 11675000
  | 10 => 11425000
  | 11 => 5575000
  | 12 => 1085000
  | 13 => 10525000
  | 14 => 10175000
  | 15 => 1225000
  | 16 => 1175000
  | 17 => 1795000
  | 18 => 8525000
  | 19 => 4025000
  | 20 => 3775000
  | 21 => 7025000
  | 22 => 1295000
  | 23 => 1475000
  | 24 => 1325000
  | 25 => 4675000
  | 26 => 4025000
  | 27 => 335000
  | 28 => 1325000
  | 29 => 1925000
  | 30 => 1175000
  | 31 => 25000
  | _ => 0

def B : ℕ → ℝ
  | 0 => 3125
  | 1 => 1200000
  | 2 => 400000
  | 3 => 1400000
  | 4 => 1800000
  | 5 => 4400000
  | 6 => 5200000
  | 7 => 300000
  | 8 => 1700000
  | 9 => 7600000
  | 10 => 8400000
  | 11 => 4600000
  | 12 => 1000000
  | 13 => 10800000
  | 14 => 11600000
  | 15 => 1550000
  | 16 => 1650000
  | 17 => 2800000
  | 18 => 14800000
  | 19 => 7800000
  | 20 => 8200000
  | 21 => 17200000
  | 22 => 3600000
  | 23 => 4700000
  | 24 => 4900000
  | 25 => 20400000
  | 26 => 21200000
  | 27 => 2200000
  | 28 => 11400000
  | 29 => 23600000
  | 30 => 24400000
  | 31 => 1575000
  | _ => 0

def C : ℕ → ℝ
  | 0 => 28284
  | 1 => 3627423
  | 2 => 728313
  | 3 => 1831389
  | 4 => 1845531
  | 5 => 3726417
  | 6 => 3768843
  | 7 => 190917
  | 8 => 968727
  | 9 => 3938547
  | 10 => 4009257
  | 11 => 2043519
  | 12 => 417189
  | 13 => 4263813
  | 14 => 4362807
  | 15 => 558609
  | 16 => 572751
  | 17 => 940443
  | 18 => 4829493
  | 19 => 2481921
  | 20 => 2552631
  | 21 => 5253753
  | 22 => 1081863
  | 23 => 1392987
  | 24 => 1435413
  | 25 => 5918427
  | 26 => 6102273
  | 27 => 629319
  | 28 => 3245589
  | 29 => 6696237
  | 30 => 6908367
  | 31 => 445473
  | _ => 0

/-- Positive exact multiplier from integer facets to determinant facets. -/
noncomputable def scale : ℕ → ℝ
  | 0 => (7071 : ℝ) / 40039062500
  | 1 => (7071 : ℝ) / 5145019531250
  | 2 => (7071 : ℝ) / 1037035156250
  | 3 => (7071 : ℝ) / 2622851562500
  | 4 => (7071 : ℝ) / 2663476562500
  | 5 => (7071 : ℝ) / 5429394531250
  | 6 => (7071 : ℝ) / 5553613281250
  | 7 => (7071 : ℝ) / 285015625000
  | 8 => (7071 : ℝ) / 1467578125000
  | 9 => (7071 : ℝ) / 6064550781250
  | 10 => (7071 : ℝ) / 6284082031250
  | 11 => (7071 : ℝ) / 3265039062500
  | 12 => (7071 : ℝ) / 680382812500
  | 13 => (7071 : ℝ) / 7106738281250
  | 14 => (7071 : ℝ) / 7440332031250
  | 15 => (7071 : ℝ) / 975781250000
  | 16 => (7071 : ℝ) / 1025781250000
  | 17 => (7071 : ℝ) / 1728441406250
  | 18 => (7071 : ℝ) / 9116113281250
  | 19 => (7071 : ℝ) / 4815039062500
  | 20 => (7071 : ℝ) / 5093164062500
  | 21 => (7071 : ℝ) / 10787207031250
  | 22 => (7071 : ℝ) / 2287035156250
  | 23 => (7071 : ℝ) / 3033203125000
  | 24 => (7071 : ℝ) / 3220703125000
  | 25 => (7071 : ℝ) / 13687988281250
  | 26 => (7071 : ℝ) / 14551269531250
  | 27 => (7071 : ℝ) / 1547570312500
  | 28 => (7071 : ℝ) / 8232226562500
  | 29 => (7071 : ℝ) / 17520800781250
  | 30 => (7071 : ℝ) / 18648144531250
  | 31 => (7071 : ℝ) / 1240625000000
  | _ => 0

/-- All normalized closed half-plane guards for the 32-facet polygon. -/
def Facets (u v : ℝ) : Prop :=
  ∀ k : ℕ, k < 32 → A k*u+B k*v ≤ C k

theorem vertex_norm (k : ℕ) (hk : k ≤ 32) :
    (p k)^2+(q k)^2 ≤ (2 : ℝ)/25 := by
  interval_cases k <;> norm_num [p, q]

set_option maxHeartbeats 2000000 in
theorem normalization (k : ℕ) (hk : k < 32) :
    0 < scale k ∧ 0 < C k ∧
      q (k+1)-q k = scale k*A k ∧
      p k-p (k+1) = scale k*B k ∧
      p k*q (k+1)-p (k+1)*q k = scale k*C k := by
  interval_cases k <;> norm_num [p, q, A, B, C, scale]

theorem raw_facet_of_facets (u v : ℝ) (h : Facets u v)
    (k : ℕ) (hk : k ≤ 31) :
    (q (k+1)-q k)*u+(p k-p (k+1))*v ≤
      p k*q (k+1)-p (k+1)*q k := by
  have hlt : k < 32 := by omega
  rcases normalization k hlt with ⟨hs, _, hx, hy, hz⟩
  rw [hx, hy, hz]
  calc
    (scale k*A k)*u+(scale k*B k)*v =
        scale k*(A k*u+B k*v) := by ring
    _ ≤ scale k*C k := mul_le_mul_of_nonneg_left (h k hlt) (le_of_lt hs)

theorem norm_of_facets (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Facets u v) : u^2+v^2 ≤ (2 : ℝ)/25 := by
  apply polygon_norm_le p q 31 u v hu hv
  · norm_num [p]
  · norm_num [q]
  · norm_num [p]
  · norm_num [q]
  · intro k hk
    exact vertex_norm k hk
  · intro k hk
    have hlt : k < 32 := by omega
    rcases normalization k hlt with ⟨hs, hC, _, _, hz⟩
    rw [hz]
    exact mul_pos hs hC
  · exact raw_facet_of_facets u v h

end Disk32

end VegaSparseHalfCertificate
