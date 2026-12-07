import W9061584.Evaluator

namespace W9061584.Search

/-- Every candidate in the exact cofactor progression is reached, for arbitrary fuel.
At zero fuel the checker returns true only after exceeding top. -/
theorem residueScan_hit {a s δ m lo top step R : ℕ} (hTop : R ≤ top)
    (hpass : residualOK lo R = true)
    (hT : tailReject m R ((2*a*R+δ)/s) lo = false)
    (fuel r k : ℕ) (he : R = r+step*k) :
    residueScan a s δ m lo top step fuel r = false := by
  induction fuel generalizing r k with
  | zero =>
    have hr : r ≤ R := by rw [he]; omega
    simp [residueScan, show ¬top<r by omega]
  | succ f ih =>
    have hr : r ≤ R := by rw [he]; omega
    have hb : ¬ top<r := by omega
    cases k with
    | zero =>
      have hEq : R = r := by simpa using he
      subst r
      simp [residueScan, hb, hpass, hT]
    | succ k =>
      have hEq : R = (r+step)+step*k := by rw [he, Nat.mul_succ]; omega
      simp [residueScan, hb, ih (r+step) k hEq]

theorem congruence_start (R M : ℕ) (hr : 0<R) :
    ∃ k, R = (if R%M=0 then M else R%M) + M*k := by
  have h := (Nat.mod_add_div R M).symm
  by_cases hz : R%M=0
  · cases he : R/M with
    | zero => simp [hz,he] at h; omega
    | succ j =>
      refine ⟨j, ?_⟩
      simpa [hz, he, Nat.mul_succ, Nat.add_comm] using h
  · exact ⟨R/M, by simpa [hz] using h⟩

/-- The reduced cofactor residue computed by crtCheck, in its exact executable form. -/
theorem cofactor_mod {x S T R δ g : ℕ} (hS : 0<S) (hg : g=Nat.gcd S x)
    (hδ : g ∣ δ) (he : S*T = x*R+δ) :
    R % (S/g) =
      ((-((δ/g : ℕ) : ℤ) * Nat.gcdA (x/g) (S/g)) % ((S/g : ℕ) : ℤ)).toNat := by
  let a := x/g
  let m := S/g
  let e := δ/g
  have gdS : g ∣ S := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have gdX : g ∣ x := by rw [hg]; exact Nat.gcd_dvd_right _ _
  have gpos : 0<g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hS
  have hm : g*m=S := by simpa [m, Nat.mul_comm] using Nat.div_mul_cancel gdS
  have ha : g*a=x := by simpa [a, Nat.mul_comm] using Nat.div_mul_cancel gdX
  have hge : g*e=δ := by simpa [e, Nat.mul_comm] using Nat.div_mul_cancel hδ
  have hc : Nat.gcd a m=1 := by
    change Nat.gcd (x/g) (S/g)=1
    rw [Nat.gcd_div gdX gdS, Nat.gcd_comm x S, ← hg, Nat.div_self gpos]
  have core : m*T = a*R+e := by
    apply Nat.eq_of_mul_eq_mul_left gpos
    calc g*(m*T) = (g*m)*T := by ring
         _ = S*T := by rw [hm]
         _ = x*R+δ := he
         _ = g*(a*R+e) := by rw [←ha,←hge]; ring
  have coreZ : (m:ℤ)*(T:ℤ)=(a:ℤ)*(R:ℤ)+(e:ℤ) := by exact_mod_cast core
  let u := Nat.gcdA a m
  let v := Nat.gcdB a m
  have bez : (a:ℤ)*u+(m:ℤ)*v=1 := by
    have b := Nat.gcd_eq_gcd_ab (x:=a) (y:=m)
    rw [hc] at b
    exact b.symm
  have eq : (R:ℤ) = -(e:ℤ)*u+(m:ℤ)*(u*(T:ℤ)+v*(R:ℤ)) := by
    calc (R:ℤ) = ((a:ℤ)*u+(m:ℤ)*v)*(R:ℤ) := by rw [bez]; ring
         _ = -(e:ℤ)*u+u*((a:ℤ)*(R:ℤ)+(e:ℤ))+(m:ℤ)*v*(R:ℤ) := by ring
         _ = _ := by rw [←coreZ]; ring
  have xr : ((R%m : ℕ) : ℤ) = (R:ℤ)%(m:ℤ) := by norm_cast
  change R%m = ((-(e:ℤ)*u)%(m:ℤ)).toNat
  have hr : (R:ℤ)%(m:ℤ) = (-(e:ℤ)*u)%(m:ℤ) := by
    conv_lhs => rw [eq]
    simp [Int.add_emod]
  calc R%m = (((R%m:ℕ):ℤ)).toNat := rfl
       _ = ((R:ℤ)%(m:ℤ)).toNat := congrArg Int.toNat xr
       _ = _ := congrArg Int.toNat hr

theorem crtCheck_hit {a s δ g m lo top R : ℕ} (ds : List ℕ) (hδ : δ∈ds)
    (hs : 0<s) (hg : g=Nat.gcd s (2*a)) (hdiv : g∣δ)
    (hr : 0<R) (htop : R≤top) {T : ℕ} (hsigma : s*T=(2*a)*R+δ)
    (hpass : residualOK lo R = true)
    (hT : tailReject m R ((2*a*R+δ)/s) lo = false) :
    crtCheck a s g m lo top (s/g) ds = false := by
  cases hcheck : crtCheck a s g m lo top (s/g) ds with
  | false => rfl
  | true =>
    unfold crtCheck at hcheck
    have hmem := List.all_eq_true.mp hcheck δ hδ
    rw [← cofactor_mod hs hg hdiv hsigma] at hmem
    obtain ⟨k,hk⟩ := congruence_start R (s/g) hr
    have hfalse := residueScan_hit htop hpass hT 18 _ k hk
    exact False.elim (by simp [hfalse] at hmem)

end W9061584.Search
