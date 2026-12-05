/- Append after InnerTwoRed.lean. -/
namespace Erdos132.InnerEquilateral

open Finset Erdos132.RankOneInner Erdos132.InnerThreeOuter Erdos132.InnerTwoRed
open OMA.R_erdos_132_R2 (dist_sq_coords)
open scoped Classical

private theorem flank {v b a c : Plane} {d : ℝ} (hd : 0<d)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d) (ac : a≠c)
    (red : 1<R d a b) (same : R d a b=R d c b) (third : R d a b=R d a c) :
    P v b a d= -1/2 ∧ (Q v b a d)^2=3/4 ∧ R d a b=3 ∧
      P v b c d=P v b a d ∧ Q v b c d= -Q v b a d := by
  obtain ⟨px,qy⟩ := reflect hd bv av cv ac same
  have ua := (radius (z:=a) hd bv).trans (R_one hd av)
  have ab := from_pin (z:=a) hd bv
  have ca := chart hd bv a c
  rw [px,qy] at ca
  have factor : (P v b a d-1)*(2*P v b a d+1)=0 := by
    nlinarith only [ua,ab,ca,third]
  have mid : P v b a d= -1/2 := by
    rcases mul_eq_zero.mp factor with h|h
    · nlinarith only [h,ab,ua,red]
    · linarith
  rw [mid] at ua ab
  exact ⟨mid,by nlinarith only [ua],by nlinarith only [ua,ab],px,qy⟩

/-- The longitudinal coordinate x of any second blue neighbor in the
equilateral case has a universal polynomial equation and a unique root
in the interval specified here. -/
theorem witness_location {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v b a c w : Plane}
    (vS : v∈S) (bS : b∈S) (aS : a∈S) (cS : c∈S) (wS : w∈S) (inn : Inner S v)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d) (wb : dist w b=d)
    (wv : w≠v) (ac : a≠c) (redA : d<dist a b) (redC : d<dist c b)
    (redAC : d<dist a c) :
    let x := P v b w d
    let y := Q v b w d
    6*x^2-9*x+2=0 ∧ 1/6<x ∧ x<1/2 ∧ x^2+y^2=2*x ∧ R d a b=3 := by
  dsimp only
  let x := P v b w d
  let y := Q v b w d
  let s := Q v b a d
  have red := (R_gt hd a b).mpr redA
  have same := R_red_eq hd rk aS bS cS bS red ((R_gt hd c b).mpr redC)
  have third := R_red_eq hd rk aS bS aS cS red ((R_gt hd a c).mpr redAC)
  obtain ⟨u,sq,three,px,qy⟩ := flank hd bv av cv ac red same third
  change s^2=3/4 at sq
  have norm : x^2+y^2=R d w v := radius hd bv
  have blue : (x-1)^2+y^2=1 := (from_pin hd bv).trans (R_one hd wb)
  have rad : x^2+y^2=2*x := by nlinarith only [blue]
  have disk : 2*x≤1 := by
    have dd := inner_dist_le hd rk vS wS inn
    rw [dist_comm] at dd
    linarith only [R_le hd dd,norm,rad]
  have xpos : 0<x := by linarith only [R_pos hd wv,norm,rad]
  have wa := chart hd bv w a
  have wc := chart hd bv w c
  rw [px,qy,u] at wc
  rw [u] at wa
  change (x- -1/2)^2+(y-s)^2=R d w a at wa
  change (x- -1/2)^2+(y- -s)^2=R d w c at wc
  have fa : R d w a=1+3*x-2*s*y := by nlinarith only [rad,sq,wa]
  have fc : R d w c=1+3*x+2*s*y := by nlinarith only [rad,sq,wc]
  have tsq : (2-3*x)^2=3*y^2 := by
    have prod : (2*s*y)^2=3*y^2 := by
      calc
        (2*s*y)^2 = 4*s^2*y^2 := by ring
        _ = 3*y^2 := by rw [sq]; ring
    by_cases fr : 1<R d w a
    · have eq := (R_red_eq hd rk wS aS aS bS fr red).trans three
      have sg : 2-3*x= -(2*s*y) := by linarith only [fa,eq]
      simpa only [sg,neg_sq] using prod
    · have fr' : 1<R d w c := by linarith
      have eq := (R_red_eq hd rk wS cS aS bS fr' red).trans three
      have sg : 2-3*x=2*s*y := by linarith only [fc,eq]
      rw [sg]
      exact prod
  obtain ⟨eq,lo,hi⟩ := Erdos132.InnerRedCap.equilateral_location rad disk
    (show 3*x+(2-3*x)=2 by ring) tsq
  exact ⟨eq,lo,hi,rad,three⟩

theorem chart_reconstruct {v b : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) (w : Plane) :
    w 0-v 0=(b 0-v 0)*P v b w d-(b 1-v 1)*Q v b w d ∧
    w 1-v 1=(b 1-v 1)*P v b w d+(b 0-v 0)*Q v b w d := by
  constructor <;> unfold P Q X Y <;> field_simp [hd.ne'] <;> rw [←bv,dist_sq_coords] <;> ring

/-- Matching longitudinal and signed transverse pin charts induce the same
similarity centered at v, hence multiply every squared mutual distance by
the common squared radial coordinate. -/
theorem same_chart_distance {v b c w t : Plane} {d : ℝ} (hd : 0<d)
    (bv : dist b v=d) (cv : dist c v=d)
    (px : P v c t d=P v b w d) (qy : Q v c t d=Q v b w d) :
    R d w t=((P v b w d)^2+(Q v b w d)^2)*R d b c := by
  obtain ⟨w0,w1⟩ := chart_reconstruct hd bv w
  obtain ⟨t0,t1⟩ := chart_reconstruct hd cv t
  rw [px,qy] at t0 t1
  have h0 : w 0-t 0=(b 0-c 0)*P v b w d-(b 1-c 1)*Q v b w d := by
    linear_combination w0-t0
  have h1 : w 1-t 1=(b 1-c 1)*P v b w d+(b 0-c 0)*Q v b w d := by
    linear_combination w1-t1
  unfold R
  rw [div_pow,div_pow,dist_sq_coords,dist_sq_coords]
  change ((w 0-t 0)^2+(w 1-t 1)^2)/d^2=_ 
  rw [h0,h1]
  ring

private theorem secondary {S : Finset Plane} {d : ℝ} {v b : Plane}
    (vS : v∈S) (bv : dist b v=d) (nonleaf : neighbors S d b≠{v}) :
    ∃ w∈S, dist w b=d ∧ w≠v := by
  classical
  by_contra! no
  apply nonleaf
  ext w
  constructor
  · intro hw
    obtain ⟨ws,wb⟩ := mem_filter.mp hw
    exact mem_singleton.mpr (no w ws wb)
  · intro hw
    obtain rfl := mem_singleton.mp hw
    exact mem_filter.mpr ⟨vS,(dist_comm _ _).trans bv⟩

private theorem pair_failure {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v b c w t : Plane}
    (bS : b∈S) (cS : c∈S) (wS : w∈S) (tS : t∈S)
    (bv : dist b v=d) (cv : dist c v=d) (bc : R d b c=3)
    (L : let x:=P v b w d; let y:=Q v b w d;
      6*x^2-9*x+2=0 ∧ 1/6<x ∧ x<1/2 ∧ x^2+y^2=2*x)
    (M : let x:=P v c t d; let y:=Q v c t d;
      6*x^2-9*x+2=0 ∧ 1/6<x ∧ x<1/2 ∧ x^2+y^2=2*x)
    (sign : (0≤Q v b w d) ↔ (0≤Q v c t d)) : False := by
  obtain ⟨lw,low,hig,rw'⟩ := L
  obtain ⟨lt',_,hit,rt⟩ := M
  have px := Erdos132.InnerRedCap.equilateral_unique lt' lw hit.le hig.le
  rw [px] at rt
  have sq : (Q v c t d)^2=(Q v b w d)^2 := by linarith only [rw',rt]
  have qy : Q v c t d=Q v b w d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact e
    · by_cases a : 0≤Q v b w d
      · have z := sign.mp a
        linarith
      · have z : ¬0≤Q v c t d := fun h => a (sign.mpr h)
        linarith
  have wt := same_chart_distance hd bv cv px qy
  rw [bc,rw'] at wt
  have upper : 1<R d w t := by linarith
  have eq := R_red_eq hd rk wS tS bS cS upper (by rw [bc]; norm_num)
  linarith

/-- For an inner site with three mutually red blue neighbors, at least
one of these boundary neighbors is a blue leaf. -/
theorem equilateral_leaf {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v a b c : Plane}
    (vS : v∈S) (aS : a∈S) (bS : b∈S) (cS : c∈S) (inn : Inner S v)
    (av : dist a v=d) (bv : dist b v=d) (cv : dist c v=d)
    (ab : d<dist a b) (bc : d<dist b c) (ca : d<dist c a) :
    neighbors S d a={v} ∨ neighbors S d b={v} ∨ neighbors S d c={v} := by
  classical
  by_contra! no
  obtain ⟨wa,waS,waA,waV⟩ := secondary vS av no.1
  obtain ⟨wb,wbS,wbB,wbV⟩ := secondary vS bv no.2.1
  obtain ⟨wc,wcS,wcC,wcV⟩ := secondary vS cv no.2.2
  have ba : d<dist b a := by rwa [dist_comm]
  have cb : d<dist c b := by rwa [dist_comm]
  have ac : d<dist a c := by rwa [dist_comm]
  obtain ⟨ea,la,ha,ra,rba⟩ := witness_location hd rk vS aS bS cS waS inn av bv cv
    waA waV (dist_pos.mp (hd.trans bc)) ba ca bc
  obtain ⟨eb,lb,hb,rb,rcb⟩ := witness_location hd rk vS bS cS aS wbS inn bv cv av
    wbB wbV (dist_pos.mp (hd.trans ca)) cb ab ca
  obtain ⟨ec,lc,hc,rc,rac⟩ := witness_location hd rk vS cS aS bS wcS inn cv av bv
    wcC wcV (dist_pos.mp (hd.trans ab)) ac bc ab
  have badAB := pair_failure hd rk bS aS wbS waS bv av rba
    ⟨eb,lb,hb,rb⟩ ⟨ea,la,ha,ra⟩
  have badBC := pair_failure hd rk cS bS wcS wbS cv bv rcb
    ⟨ec,lc,hc,rc⟩ ⟨eb,lb,hb,rb⟩
  have badCA := pair_failure hd rk aS cS waS wcS av cv rac
    ⟨ea,la,ha,ra⟩ ⟨ec,lc,hc,rc⟩
  by_cases sa : 0≤Q v a wa d <;> by_cases sb : 0≤Q v b wb d <;> by_cases sc : 0≤Q v c wc d <;> tauto

end Erdos132.InnerEquilateral

#print axioms Erdos132.InnerEquilateral.witness_location
#print axioms Erdos132.InnerEquilateral.same_chart_distance
#print axioms Erdos132.InnerEquilateral.equilateral_leaf
