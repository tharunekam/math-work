import RelativeChains
import ExteriorCut

/-! Integral elementary transfers along allowed exterior edges of a forbidden ridge. -/
namespace W112.RidgeTransport

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.ExteriorCut

variable {m n : ℕ}

def Avoids (P : Family m) (c : Face m → ℤ) : Prop :=
  ∀ t, (∃ s ∈ P, s ⊆ t) → c t = 0

def star (r : Face m) (c : Face m → ℤ) (v : Fin m) : ℤ :=
  sgn (insert v r) v * c (insert v r)

def delta (v y : Fin m) : ℤ := if y=v then 1 else 0

def Realizable (P : Family m) (r : Face m) (n : ℕ) (g : Fin m → ℤ) : Prop :=
  ∃ c : Face m → ℤ, Grade (n+1) c ∧ Avoids P c ∧ (∀ s, bd c s=0) ∧
    ∀ y, y ∉ r → star r c y = g y

private theorem scale_bd (b : Face m → ℤ) (k : ℤ) (s : Face m) :
    bd (fun t => k*b t) s = k*bd b s := by
  unfold bd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem realize_zero (P : Family m) (r : Face m) (n : ℕ) :
    Realizable P r n (fun _ => 0) := by
  refine ⟨fun _ => 0,fun _ h => (h rfl).elim,fun _ _ => rfl,?_,?_⟩
  · intro s
    simp [bd]
  · intro y _
    simp [star]

private theorem realize_add_mul {P : Family m} {r : Face m} {g h : Fin m → ℤ}
    (x : Realizable P r n g) (y : Realizable P r n h) (k : ℤ) :
    Realizable P r n (fun v => g v + k*h v) := by
  obtain ⟨c,gc,ac,zc,sc⟩ := x
  obtain ⟨d,gd,ad,zd,sd⟩ := y
  refine ⟨fun a => c a + k*d a,?_,?_,?_,?_⟩
  · intro a nz
    by_cases h0 : c a=0
    · exact gd a (fun e => nz (by simp [h0,e]))
    · exact gc a h0
  · intro a ha
    simp [ac a ha,ad a ha]
  · intro a
    rw [bd_add_mul,zc,zd]
    ring
  · intro a ha
    rw [←sc a ha,←sd a ha]
    unfold star
    ring

/-- The boundary of the actual simplex r+v+w, normalized by an orientation
sign, transfers one integral signed coefficient from w to v. -/
theorem edge_transfer {P : Family m} {r : Face m} {v w : Fin m}
    (hr : r.card=n) (edge : GoodEdge P r v w) :
    Realizable P r n (fun y => delta v y - delta w y) := by
  classical
  obtain ⟨vw,av,aw,free⟩ := edge
  let T := insert w (insert v r)
  let atom : Face m → ℤ := fun t => if T=t then 1 else 0
  let b := bd atom
  have wout : w ∉ insert v r := fun e => (Finset.mem_insert.mp e).elim vw.symm aw.1
  have size : T.card=n+2 := by
    change (insert w (insert v r)).card=n+2
    rw [Finset.card_insert_of_notMem wout,Finset.card_insert_of_notMem av.1,hr]
  have gb : Grade (n+1) b := by
    intro t nz
    have eq := (bd_unit_support nz).2
    omega
  have ab : Avoids P b := by
    rintro t ⟨s,hs,sub⟩
    by_contra nz
    exact free s hs (sub.trans (bd_unit_support nz).1)
  have other (y : Fin m) (hy : y ∉ r) (yv : y ≠ v) (yw : y ≠ w) :
      star r b y=0 := by
    have zero : b (insert y r)=0 := by
      by_contra nz
      have h := (bd_unit_support nz).1 (Finset.mem_insert_self y r)
      exact (Finset.mem_insert.mp h).elim yw (fun e => (Finset.mem_insert.mp e).elim yv hy)
    simp [star,zero]
  let e := star r b v
  have esign : e = sgn (insert v r) v * sgn T w := by
    change _ * bd (fun t : Face m => if insert w (insert v r)=t then 1 else 0) (insert v r) = _
    rw [bd_unit_insert _ wout]
  have ee : e*e=1 := by
    rw [esign]
    calc
      _ = (sgn (insert v r) v * sgn (insert v r) v) * (sgn T w * sgn T w) := by ring
      _ = 1 := by rw [sgn_square,sgn_square,one_mul]
  let D : Finset (Fin m) := Finset.univ \ r
  have vd : v ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,av.1⟩
  have wd : w ∈ D.erase v := Finset.mem_erase.mpr ⟨vw.symm,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,aw.1⟩⟩
  have closed : ∑ y ∈ D, star r b y = 0 := bd_bd atom r
  rw [←Finset.sum_erase_add D (star r b) vd,←Finset.sum_erase_add (D.erase v) (star r b) wd] at closed
  have rest : ∑ y ∈ (D.erase v).erase w, star r b y = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨yw,hv'⟩ := Finset.mem_erase.mp hy
    obtain ⟨yv,yd⟩ := Finset.mem_erase.mp hv'
    exact other y (Finset.mem_sdiff.mp yd).2 yv yw
  rw [rest,zero_add] at closed
  have sw : star r b w = -e := by dsimp [e]; omega
  refine ⟨fun t => e*b t,?_,?_,?_,?_⟩
  · intro t nz
    exact gb t (fun h => nz (by rw [h,mul_zero]))
  · intro t ht
    rw [ab t ht,mul_zero]
  · intro t
    rw [scale_bd]
    change e * bd (bd atom) t = 0
    rw [bd_bd,mul_zero]
  · intro y hy
    have linear : star r (fun t => e*b t) y = e*star r b y := by unfold star; ring
    rw [linear]
    by_cases yv : y=v
    · subst y
      change e*e = _
      simp [ee,delta,vw]
    · by_cases yw : y=w
      · subst y
        simp [sw,ee,delta,vw.symm]
      · simp [other y hy yv yw,delta,yv,yw]

/-- A path transports a signed coefficient integrally while preserving every
previous forbidden ridge. -/
theorem path_transfer {P : Family m} {r : Face m} {v w : Fin m} (hr : r.card=n)
    (path : Relation.ReflTransGen (GoodEdge P r) v w) :
    Realizable P r n (fun y => delta v y - delta w y) := by
  induction path with
  | refl => simpa using realize_zero P r n
  | tail _ edge ih =>
    have h := realize_add_mul ih (edge_transfer hr edge) 1
    convert h using 1
    funext y
    ring

end W112.RidgeTransport
