import WilsonZeroCoupling
import WilsonTraceCovariance

namespace W9061591.WilsonZeroCoupling
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonLocalEnergy WilsonUV MeasureTheory ProbabilityTheory

theorem zero_pair_of_untouched {g : GaugeGroup} (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (N p : ℕ) (x y : Site (latticeSize N p))
    (i j k m : Axis) (ij : i ≠ j) (km : k ≠ m)
    (h1 : (y,k) ≠ (x,i)) (h2 : (y+Pi.single k 1,m) ≠ (x,i))
    (h3 : (y+Pi.single m 1,k) ≠ (x,i)) (h4 : (y,m) ≠ (x,i)) :
    ∫ U, centeredValue g 0 haar i j N p x U*centeredValue g 0 haar k m N p y U ∂law g 0 haar N p = 0 := by
  let L := latticeSize N p
  let μ := law g 0 haar N p
  let X := fun U : Configuration g L => traceReal (plaquette U x i j)
  let A := ∫ U, X U ∂μ
  let V := Real.sqrt (variance X μ)
  let f := fun q : g.image => (traceReal q-A)/V
  let b := centeredValue g 0 haar k m N p y
  have fc : Continuous f := ((traceReal_continuous g).sub continuous_const).div_const _
  have bc : Continuous b := Complex.continuous_re.comp ((standardizedTrace g 0 haar k m).continuous N p y)
  have inv (h : g.image) (U : Configuration g L) : b (translate (x,i) h U) = b U := by
    change (traceReal (plaquette (translate (x,i) h U) y k m)-_)/_=(traceReal (plaquette U y k m)-_)/_
    rw [unchanged_plaquette (x,i) y k m h1 h2 h3 h4]
  have eqμ : μ = wilsonLaw g L 0 haar := by dsimp only [μ,law,L]; rw [zero_mul]
  have hb : (∫ U, b U ∂μ)=0 :=
    (normalized_statistics g hg 0 (by norm_num) haar k m km N p y).1
  have large : 1 < L.val := by change 1 < (p+2)*(N+2); nlinarith
  change (∫ U, f (plaquette U x i j)*b U ∂μ) = 0
  rw [eqμ,link_factorization L large haar x i j ij f fc b bc inv,← eqμ,hb,mul_zero]

theorem zero_pair_of_disjoint_axes {g : GaugeGroup} (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (N p : ℕ) (x y : Site (latticeSize N p))
    (i j k m : Axis) (ij : i ≠ j) (km : k ≠ m) (ki : k ≠ i) (mi : m ≠ i) :
    ∫ U, centeredValue g 0 haar i j N p x U*centeredValue g 0 haar k m N p y U ∂law g 0 haar N p = 0 :=
  zero_pair_of_untouched hg haar N p x y i j k m ij km
    (fun e => ki (congrArg Prod.snd e)) (fun e => mi (congrArg Prod.snd e))
    (fun e => ki (congrArg Prod.snd e)) (fun e => mi (congrArg Prod.snd e))

end W9061591.WilsonZeroCoupling
