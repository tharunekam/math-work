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
    change star r (fun s => c s + k*d s) a = g a + k*h a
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
    exact gb t (fun h => nz (by simp [h]))
  · intro t ht
    change e*b t = 0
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


private theorem realize_sum {P : Family m} {r : Face m} (S : Finset (Fin m))
    (k : Fin m → ℤ) (g : Fin m → Fin m → ℤ)
    (h : ∀ v ∈ S, Realizable P r n (g v)) :
    Realizable P r n (fun y => ∑ v ∈ S, k v*g v y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using realize_zero P r n
  | @insert v S hv ih =>
    have rest := ih (fun w hw => h w (Finset.mem_insert_of_mem hw))
    have both := realize_add_mul rest (h v (Finset.mem_insert_self _ _)) (k v)
    convert both using 1
    funext y
    rw [Finset.sum_insert hv]
    ring

/-- Eliminate all filling coefficients above a chosen ridge along the connected
exterior graph, leaving the boundary and earlier avoided ridges fixed. -/
theorem remove_ridge {P : Family m} {r : Face m} (hr : r.card=n)
    (connected : Joined P r) (f : Face m → ℤ) (gf : Grade (n+1) f) (af : Avoids P f)
    (zero : bd f r=0) :
    ∃ f' : Face m → ℤ, Grade (n+1) f' ∧ Avoids (insert r P) f' ∧ ∀ s, bd f' s=bd f s := by
  classical
  let D : Finset (Fin m) := Finset.univ \ r
  let A := D.filter (Allowed P r)
  let g := star r f
  have allowed (v : Fin m) : v ∈ A ↔ Allowed P r v := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h.1⟩,h⟩
  have van (v : Fin m) (hv : v ∉ r) (ha : v ∉ A) : g v=0 := by
    have f0 : f (insert v r)=0 := by
      by_contra nz
      apply ha
      exact (allowed v).mpr ⟨hv,fun s hs sub => nz (af _ ⟨s,hs,sub⟩)⟩
    simp [g,star,f0]
  have total : ∑ v ∈ A, g v = 0 := by
    calc
      _ = ∑ v ∈ D, g v := Finset.sum_subset (Finset.filter_subset _ _) (fun v hv no =>
        van v (Finset.mem_sdiff.mp hv).2 no)
      _ = 0 := zero
  have solve : Realizable P r n g := by
    by_cases nonempty : A.Nonempty
    · obtain ⟨root,hroot⟩ := nonempty
      let step (v y : Fin m) := delta v y - delta root y
      have moves (v : Fin m) (hv : v ∈ A) : Realizable P r n (step v) :=
        path_transfer hr (connected v root ((allowed v).mp hv) ((allowed root).mp hroot))
      obtain ⟨b,gb,ab,zb,corr⟩ := realize_sum A g step moves
      refine ⟨b,gb,ab,zb,?_⟩
      intro y hy
      rw [corr y hy]
      change (∑ v ∈ A, g v*(delta v y-delta root y)) = g y
      simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,total,zero_mul,sub_zero]
      by_cases ha : y ∈ A
      · simp [delta,mul_ite,ha]
      · simp [delta,mul_ite,ha,van y hy ha]
    · obtain ⟨b,gb,ab,zb,corr⟩ := realize_zero P r n
      refine ⟨b,gb,ab,zb,?_⟩
      intro y hy
      rw [corr y hy,van y hy (fun ha => nonempty ⟨y,ha⟩)]
  obtain ⟨b,gb,ab,zb,corr⟩ := solve
  let f' (t : Face m) := f t+(-1)*b t
  have gf' : Grade (n+1) f' := by
    intro s nz
    by_cases h : f s=0
    · exact gb s (fun e => nz (by simp [f',h,e]))
    · exact gf s h
  refine ⟨f',gf',?_,?_⟩
  · rintro t ⟨s,hs,st⟩
    rcases Finset.mem_insert.mp hs with eq | old
    · subst s
      by_contra nz
      have size := gf' t nz
      have nsub : ¬t ⊆ r := by
        intro h
        have le := Finset.card_le_card h
        omega
      obtain ⟨v,vt,vr⟩ := Finset.not_subset.mp nsub
      have teq : insert v r=t := Finset.eq_of_subset_of_card_le (Finset.insert_subset vt st) (by
        rw [Finset.card_insert_of_notMem vr,hr,size])
      have eq := corr v vr
      change sgn (insert v r) v*b (insert v r) = sgn (insert v r) v*f (insert v r) at eq
      have same : b (insert v r)=f (insert v r) :=
        mul_left_cancel₀ (sign_ne_zero _ _) eq
      rw [teq] at same
      exact nz (by simp [f',same])
    · simp [f',af t ⟨s,old,st⟩,ab t ⟨s,old,st⟩]
  · intro s
    change bd (fun t => f t+(-1)*b t) s = bd f s
    rw [bd_add_mul,zb]
    ring

/-- Order-dependent criterion for forbidding a ridge family. -/
inductive Removable {m : ℕ} : Family m → Prop
  | empty : Removable ∅
  | insert {P : Family m} {r : Face m} : Removable P → Joined P r → Removable (insert r P)

/-- A registered ridge cycle zero on R bounds a top chain avoiding R under a
sequence of connected exterior removals. -/
theorem fill_avoiding_of_removable {p : ℕ} (a : Fin m) {R : Family m} (order : Removable R)
    (degree : ∀ r ∈ R, r.card=p+2) (z : Face m → ℤ) (gz : Grade (p+2) z)
    (closed : ∀ t, bd z t=0) (zero : ∀ r ∈ R, z r=0) :
    ∃ f : Face m → ℤ, Grade (p+3) f ∧ Avoids R f ∧ ∀ t, bd f t=z t := by
  classical
  induction order with
  | empty =>
    have coned : Acyclic (Finset.univ : Family m) := acyclic_cone a (fun _ _ => Finset.mem_univ _)
    obtain ⟨f,gf,fill⟩ := coned (p+1) z (fun s hs => ⟨Finset.mem_univ _,gz s hs⟩) closed
    exact ⟨f,fun t ht => (gf t ht).2,by simp [Avoids],fill⟩
  | @insert P r previous joined ih =>
    obtain ⟨f,gf,af,fill⟩ := ih (fun s hs => degree s (Finset.mem_insert_of_mem hs))
      (fun s hs => zero s (Finset.mem_insert_of_mem hs))
    obtain ⟨f',gf',af',same⟩ := remove_ridge (degree r (Finset.mem_insert_self _ _)) joined f gf af
      ((fill r).trans (zero r (Finset.mem_insert_self _ _)))
    exact ⟨f',gf',af',fun s => (same s).trans (fill s)⟩

/-- A family strictly smaller than the number of exterior vertices admits such
an order in the original simplicial complex. -/
theorem removable_of_small {R : Family m} (degree : ∀ r ∈ R, r.card=n)
    (small : R.card < m-n) : Removable R := by
  classical
  induction R using Finset.induction_on with
  | empty => exact .empty
  | @insert r P fresh ih =>
    have degP (s : Face m) (hs : s ∈ P) : s.card=n := degree s (Finset.mem_insert_of_mem hs)
    have bound : P.card+1 < m-n := by simpa only [Finset.card_insert_of_notMem fresh] using small
    exact Removable.insert (ih degP (by omega))
      (joined_of_small (degree r (Finset.mem_insert_self _ _)) fresh degP (by omega))

end W112.RidgeTransport
