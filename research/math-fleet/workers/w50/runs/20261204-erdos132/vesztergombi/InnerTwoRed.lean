/- Append after the canonical R2 reduction, RankOneInner, and InnerThreeOuter.
   Import InnerRedCap separately. -/
namespace Erdos132.InnerTwoRed

open Finset Erdos132.RankOneInner Erdos132.InnerThreeOuter
open OMA.R_erdos_132_R2 (dist_sq_coords)
open scoped Classical

noncomputable def P (v b z : Plane) (d : ℝ) := X v b z/d^2
noncomputable def Q (v b z : Plane) (d : ℝ) := Y v b z/d^2
noncomputable def R (d : ℝ) (z t : Plane) := (dist z t/d)^2

theorem chart {v b : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) (z t : Plane) :
    (P v b z d-P v b t d)^2+(Q v b z d-Q v b t d)^2=R d z t := by
  have raw : (X v b z-X v b t)^2+(Y v b z-Y v b t)^2=
      (dist b v)^2*(dist z t)^2 := by
    simp only [X,Y,dist_sq_coords]
    ring
  unfold P Q R
  rw [←sub_div,←sub_div,div_pow,div_pow,←add_div,raw,bv,div_pow]
  field_simp
  <;> ring

theorem chart_origin (v b : Plane) (d : ℝ) : P v b v d=0 ∧ Q v b v d=0 := by
  simp [P,Q,X,Y]

theorem chart_pin {v b : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) :
    P v b b d=1 ∧ Q v b b d=0 := by
  have h : X v b b=(dist b v)^2 := by rw [dist_sq_coords]; unfold X; ring
  have k : Y v b b=0 := by unfold Y; ring
  simp [P,Q,h,k,bv,hd.ne']

theorem radius {v b z : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) :
    (P v b z d)^2+(Q v b z d)^2=R d z v := by
  simpa only [(chart_origin v b d).1,(chart_origin v b d).2,sub_zero] using chart hd bv z v

theorem from_pin {v b z : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) :
    (P v b z d-1)^2+(Q v b z d)^2=R d z b := by
  simpa only [(chart_pin hd bv).1,(chart_pin hd bv).2,sub_zero] using chart hd bv z b

theorem R_one {d : ℝ} (hd : 0<d) {z t : Plane} (eq : dist z t=d) : R d z t=1 := by
  simp [R,eq,hd.ne']

theorem R_gt {d : ℝ} (hd : 0<d) (z t : Plane) : 1<R d z t ↔ d<dist z t := by
  have h := sq_lt_sq₀ (a:=(1:ℝ)) (b:=dist z t/d) (by norm_num) (div_nonneg dist_nonneg hd.le)
  simpa [R,lt_div_iff₀ hd] using h

theorem R_le {d : ℝ} (hd : 0<d) {z t : Plane} (le : dist z t≤d) : R d z t≤1 :=
  le_of_not_gt (fun h => (not_lt_of_ge le) ((R_gt hd z t).mp h))

theorem R_pos {d : ℝ} (hd : 0<d) {z t : Plane} (ne : z≠t) : 0<R d z t :=
  sq_pos_of_pos (div_pos (dist_pos.mpr ne) hd)

theorem R_red_eq {S : Finset Plane} {d : ℝ} (hd : 0<d) (rk : (upper S d).card≤1)
    {a b z t : Plane} (aS : a∈S) (bS : b∈S) (zS : z∈S) (tS : t∈S)
    (ab : 1<R d a b) (zt : 1<R d z t) : R d a b=R d z t := by
  have eq := card_le_one.mp rk _ (realized_upper aS bS ((R_gt hd a b).mp ab) hd)
    _ (realized_upper zS tS ((R_gt hd z t).mp zt) hd)
  simp only [R,eq]

/-- In the unit pin chart, two distinct equidistant flanks are conjugates. -/
theorem reflect {v b a c : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d)
    (av : dist a v=d) (cv : dist c v=d) (ac : a≠c)
    (same : R d a b=R d c b) :
    P v b c d=P v b a d ∧ Q v b c d= -Q v b a d := by
  have ua := (radius (z:=a) hd bv).trans (R_one hd av)
  have uc := (radius (z:=c) hd bv).trans (R_one hd cv)
  have ab := from_pin (z:=a) hd bv
  have cb := from_pin (z:=c) hd bv
  have ex : P v b c d=P v b a d := by nlinarith only [ua,uc,ab,cb,same]
  refine ⟨ex,?_⟩
  rw [ex] at uc
  have eq : (Q v b c d)^2=(Q v b a d)^2 := by linarith only [ua,uc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with yy | yy
  · have h := chart hd bv a c
    rw [ex,yy] at h
    have pos := R_pos hd ac
    simp at h
    linarith
  · exact yy

private theorem secondary_forbidden {S : Finset Plane} {d : ℝ}
    (hd : 0<d) (rk : (upper S d).card≤1) {v b a c w : Plane}
    (vS : v∈S) (bS : b∈S) (aS : a∈S) (cS : c∈S) (wS : w∈S) (inn : Inner S v)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d) (bw : dist w b=d)
    (short : dist a c≤d) (redB : d<dist a b) (redW : d<dist w a)
    (px : P v b c d=P v b a d) (qy : Q v b c d= -Q v b a d) : False := by
  let u := P v b a d
  let s := Q v b a d
  let x := P v b w d
  let y := Q v b w d
  have unit : u^2+s^2=1 := (radius hd bv).trans (R_one hd av)
  have blue : (x-1)^2+y^2=1 := (from_pin hd bv).trans (R_one hd bw)
  have disk : x^2+y^2≤1 := (radius hd bv).trans_le (R_le hd (by
    rw [dist_comm]; exact inner_dist_le hd rk vS wS inn))
  have farPin := from_pin (z:=a) hd bv
  change (u-1)^2+s^2=R d a b at farPin
  have large := (R_gt hd a b).mpr redB
  have redLength : R d a b=2-2*u := by nlinarith only [unit,farPin]
  have neg : u<1/2 := by linarith
  have len := chart hd bv a c
  rw [px,qy] at len
  change (u-u)^2+(s- -s)^2=R d a c at len
  have short' : 4*s^2≤1 := by nlinarith only [len,R_le hd short]
  have wx := (chart hd bv w a).trans (R_red_eq hd rk wS aS aS bS ((R_gt hd w a).mpr redW) large)
  change (x-u)^2+(y-s)^2=R d a b at wx
  have forced := Erdos132.InnerRedCap.two_red_cap unit short' neg disk blue (wx.trans redLength)
  have cap := chart hd bv w c
  rw [px,qy,sub_neg_eq_add] at cap
  change (x-u)^2+(y+s)^2=R d w c at cap
  have wc : R d w c=2 := cap.symm.trans forced.1
  have eq := R_red_eq hd rk wS cS aS bS (by rw [wc]; norm_num) large
  linarith only [wc,eq,redLength,forced.2]

/-- If the two chords from b to the other boundary neighbors are red and
their remaining chord is short, b has just the blue neighbor v. -/
theorem two_red_leaf {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v b a c : Plane}
    (vS : v∈S) (bS : b∈S) (aS : a∈S) (cS : c∈S) (inn : Inner S v)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d) (ac : a≠c)
    (short : dist a c≤d) (redA : d<dist a b) (redC : d<dist c b) :
    neighbors S d b={v} := by
  classical
  have same := R_red_eq hd rk aS bS cS bS ((R_gt hd a b).mpr redA) ((R_gt hd c b).mpr redC)
  obtain ⟨px,qy⟩ := reflect hd bv av cv ac same
  ext w
  constructor
  · intro hw
    obtain ⟨wS,wb⟩ := mem_filter.mp hw
    apply mem_singleton.mpr
    by_contra ne
    by_cases f : d<dist w a
    · exact secondary_forbidden hd rk vS bS aS cS wS inn bv av cv wb short redA f px qy
    have fc : d<dist w c := by
      apply (R_gt hd w c).mp
      have ua := (radius (z:=a) hd bv).trans (R_one hd av)
      have rwv := radius (z:=w) hd bv
      have bw := (from_pin (z:=w) hd bv).trans (R_one hd wb)
      have xw : 0<P v b w d := by nlinarith only [R_pos hd ne,rwv,bw]
      have fp := from_pin (z:=a) hd bv
      have ua' : 0<1-P v b a d := by nlinarith only [ua,fp,(R_gt hd a b).mpr redA]
      have near := R_le hd (le_of_not_gt f)
      have wa := chart hd bv w a
      have wc := chart hd bv w c
      rw [px,qy] at wc
      nlinarith only [near,wa,wc,bw,ua,mul_pos xw ua']
    exact secondary_forbidden hd rk vS bS cS aS wS inn bv cv av wb
      (by rwa [dist_comm]) redC fc px.symm (by rw [qy,neg_neg])
  · intro hw
    obtain rfl := mem_singleton.mp hw
    exact mem_filter.mpr ⟨vS,(dist_comm _ _).trans bv⟩

end Erdos132.InnerTwoRed

#print axioms Erdos132.InnerTwoRed.two_red_leaf
