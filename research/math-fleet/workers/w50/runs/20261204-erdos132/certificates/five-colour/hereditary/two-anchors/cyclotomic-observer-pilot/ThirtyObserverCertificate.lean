import ThirtyObserverPolynomials

namespace Erdos132.ThirtyObserverPilot
open Polynomial CyclotomicSplitModel

instance : Fact (Nat.Prime 1201) := ⟨by norm_num⟩
abbrev K := ZMod 1201

theorem phase : IsPrimitiveRoot (200 : K) 30 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · decide +kernel
  · have checked : ∀j : Fin 30,j.val≠0→(200:K)^j.val≠1 := by decide +kernel
    intro j positive small eq
    exact checked ⟨j,small⟩ positive.ne' eq

def witnesses : Array (Array Nat × Array Nat) := #[
  (#[846,83,331,428],#[649,42,885,773]),
  (#[39,1008,788,558],#[255,1067,730,643]),
  (#[552,449,728,681],#[943,1007,466,520]),
  (#[698,483,683,1196],#[797,647,414,5]),
  (#[677,1190,174,905],#[818,464,635,296]),
  (#[395,612,1165,361],#[1100,701,579,840]),
  (#[532,1142,770,829],#[963,1099,620,372]),
  (#[130,49,110,335],#[164,556,853,866]),
  (#[756,767,740,816],#[739,1089,860,385]),
  (#[143,1096,247,683],#[151,500,268,518]),
  (#[962,4,575,268],#[533,372,916,933]),
  (#[651,987,218,1030],#[844,1087,789,171]),
  (#[738,727,97,246],#[757,34,456,955]),
  (#[1106,800,372,197],#[389,1130,603,1004]),
  (#[262,799,841,353],#[32,630,16,848]),
  (#[1146,739,85,34],#[349,587,1131,1167]),
  (#[1073,1083,1096,151],#[422,467,665,1050]),
  (#[1000,1123,1005,830],#[495,503,261,371]),
  (#[496,615,786,1026],#[999,391,971,175]),
  (#[890,608,727,324],#[605,718,1000,877]),
  (#[892,363,430,196],#[603,807,4,1005]),
  (#[205,242,1093,37],#[89,522,223,1164]),
  (#[903,824,817,6],#[592,596,520,1195]),
  (#[1154,9,219,309],#[341,33,27,892]),
  (#[995,75,105,117],#[500,912,333,1084]),
  (#[614,127,295,393],#[881,811,799,808]),
  (#[464,1063,1167,899],#[1031,331,140,302]),
  (#[765,136,236,411],#[730,1012,813,790]),
  (#[969,809,140,532],#[526,195,382,669]),
  (#[854,1135,1195,940],#[641,214,461,261]),
  (#[208,1190,1113,351],#[86,756,1133,850]),
  (#[819,238,483,909],#[676,911,345,292]),
  (#[1052,141,400,361],#[443,550,1128,840]),
  (#[901,179,82,366],#[594,652,515,835]),
  (#[549,485,285,47],#[946,370,427,1154]),
  (#[1198,868,688,939],#[297,376,900,262]),
  (#[39,360,778,978],#[255,1168,493,223]),
  (#[14,726,205,497],#[280,1183,958,704]),
  (#[909,300,704,1158],#[586,602,123,43]),
  (#[488,178,725,1020],#[1007,176,288,181]),
  (#[225,64,693,764],#[69,42,1119,437]),
  (#[503,449,162,389],#[992,990,1185,812]),
  (#[712,271,1058,845],#[783,173,197,356]),
  (#[1170,1093,932,204],#[325,639,318,997]),
  (#[829,181,19,388],#[666,107,229,813])]
def u (h : Fin 45) (j : Fin 4) : K := (witnesses[h.val]!).1[j.val]!
def v (h : Fin 45) (j : Fin 4) : K := (witnesses[h.val]!).2[j.val]!

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem finite_identities : ∀(h : Fin 45) (j : Fin 8),
    mult (u h) (coeffs (200:K) 0 0) j+mult (v h) (coeffs (200:K) 3 h) j=
    if j=0 then 1 else 0 := by decide +kernel

theorem leading : coeffs (200:K) 0 0 4≠0 ∧ ∀h : Fin 45,coeffs (200:K) 3 h 4≠0 := by decide +kernel

theorem excluded {z : ℂ} (hz : IsPrimitiveRoot z 30) (w : ℂ) (h : Fin 45)
    (first : (poly (coeffs z 0 0)).eval w=0)
    (next : (poly (coeffs z 3 h)).eval w=0) : False := by
  let R:=Coeff 30
  let z0 : R:=AdjoinRoot.root (cyclotomic 30 ℤ)
  let actual : R→+*ℂ:=specialize (by decide) hz
  let finite : R→+*K:=specialize (by decide) phase
  let f:=poly (coeffs z0 0 0)
  let g:=poly (coeffs z0 3 h)
  have fa : actual z0=z := specialize_root (by decide) hz
  have ff : finite z0=200 := specialize_root (by decide) phase
  have passed : resultant (f.map finite) (g.map finite) 4 4≠0 := by
    change resultant ((poly (coeffs z0 0 0)).map finite) ((poly (coeffs z0 3 h)).map finite) 4 4≠0
    rw [map_poly,map_poly,ff]
    have witness:=match_bezout (u h) (v h) _ _ (finite_identities h)
    have good:=resultant_ne_zero _ _ witness
    rw [top_degree _ leading.1,top_degree _ (leading.2 h)] at good
    exact good
  have first' : f.eval₂ actual w=0 := by
    change (poly (coeffs z0 0 0)).eval₂ actual w=0
    rw [eval₂_eq_eval_map,map_poly,fa]
    exact first
  have next' : g.eval₂ actual w=0 := by
    change (poly (coeffs z0 3 h)).eval₂ actual w=0
    rw [eval₂_eq_eval_map,map_poly,fa]
    exact next
  exact CyclotomicPolynomialSieve.no_common_root actual (faithful (by decide) hz) finite f g
    (m:=4) (n:=4) (bound _) (bound _) (Or.inl (by decide)) passed w first' next'

end Erdos132.ThirtyObserverPilot
#print axioms Erdos132.ThirtyObserverPilot.phase
#print axioms Erdos132.ThirtyObserverPilot.finite_identities
#print axioms Erdos132.ThirtyObserverPilot.excluded
