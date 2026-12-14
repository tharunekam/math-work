import FaceLayer9
import ConeCovers
import RouterFinal
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160RouterFinal

theorem links_append {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U)
    {xs ys : List (List U)} {ks ls : List K}
    (hxs : links archived xs ks = true) (hys : links archived ys ls = true) :
    links archived (xs ++ ys) (ks ++ ls) = true := by
  induction xs generalizing ks with
  | nil =>
    cases ks with
    | nil => exact hys
    | cons _ _ => cases hxs
  | cons vs xs ih =>
    cases ks with
    | nil => cases hxs
    | cons k ks =>
      have hparts :
          vs.all (fun u => decide (u ∈ List.ofFn (archived k))) = true ∧
            links archived xs ks = true :=
        Bool.and_eq_true_iff.mp hxs
      exact Bool.and_eq_true_iff.mpr ⟨hparts.1, ih (ks := ks) hparts.2⟩

end W160RouterFinal

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def topDen : X → ℕ := ![60,60,60,60,60,60,60,60,60,60]
def topNum : X → Fin 10 → ℤ := ![![2,-13,50,0,-36,-13,4,2,-15,20],![2,2,-20,-10,4,2,4,2,15,0],![-3,2,0,0,-6,2,4,2,0,0],![-3,2,0,0,4,2,-6,2,0,0],![2,2,-10,0,4,2,4,-3,0,0],![2,2,0,-10,4,2,4,-3,0,0],![2,2,0,0,-6,-3,4,2,0,0],![2,-3,0,0,4,2,-6,2,0,0],![-3,-3,10,10,-6,-3,-6,2,0,0],![2,-3,0,0,4,-3,4,-3,0,0]]
theorem topSpan (w : X → ℝ) : w ∈ space vertices basis884 := by
  apply from_all_axes
  intro i
  apply in_span (fun x => if x=i then (1:ℤ) else 0) (fun j => vertices (basis884 j)) (topDen i) (topNum i)
  · exact (by decide +kernel : ∀ k : X, 0 < topDen k) i
  · exact (by decide +kernel : ∀ (k x : X), (topDen k : ℤ)*(if x=k then 1 else 0) = ∑ j, topNum k j * vertices (basis884 j) x) i
#print axioms topSpan

def assignments : List (Fin 1006) := #[436,437,492,493,571,573,572,574,9,11,38,40,36,7,15,48,54,56,55,57,49,58,0,1,3,6,19,10,13,39,41,37,8,20,60,90,92,126,125,127,128,156,157,61,62,96,97,318,319,336,337,89,334,335,91,93,94,95,145,146,139,142,147,149,151,140,143,148,150,152,141,144,153,575,167,161,163,168,170,172,162,165,169,171,174,664,173,164,166,525,638,639,524,526,527,528,640,641,564,566,563,560,561,562,568,576,578,579,569,565,567,570,577,244,246,260,249,239,240,238,235,236,237,241,242,243,248,224,232,214,216,217,222,234,218,219,225,226,227,229,220,228,221,231,230,245,247,827,828,754,750,751,752,753,761,738,748,730,731,732,737,749,733,734,739,740,741,744,735,742,736,747,745,756,759,755,758,757,760,743,746,215,223,233,258,259,723,724,957,961,725,345,346,348,706,716,698,699,700,705,717,262,263,726,727,277,280,517,522,554,721,722,275,261,264,291,296,297,298,292,299,548,550,549,551,556,558,340,347,519,523,552,553,555,701,702,707,708,709,712,703,710,704,715,713,728,729,824,825,826,276,278,279,786,787,788,781,782,789,764,765,767,772,665,666,667,673,498,499,502,503,504,500,501,505,518,520,521,674,675,676,691,718,719,720,818,820,821,819,822,823,915,963,917,919,948,950,952,955,960,692,956,693,343,344,687,688,689,690,694,282,695,495,514,515,546,697,290,545,339,516,547,696,813,926,284,312,373,396,814,314,660,662,403,404,387,434,435,605,634,637,663,815,497,783,784,790,766,768,773,601,602,600,603,635,636,777,778,816,817,557,559,105,12,14,21,53,106,137,138,2,5,18,80,82,85,86,116,117,711,714,211,212,213,256,257,986,982,983,4,16,17,978,979,975,980,988,989,927,928,930,945,837,838,840,842,63,64,71,72,73,68,69,75,81,83,84,844,845,846,892,894,895,896,996,998,997,999,1000,1001,942,943,852,885,920,921,923,936,937,933,935,932,934,43,23,27,50,65,66,67,51,78,320,322,321,323,329,330,100,114,293,294,326,327,328,439,442,447,450,452,454,441,449,444,458,461,471,476,987,984,985,944,853,922,924,939,941,938,940,52,331,101,295,332,486,958,854,104,856,857,990,136,991,644,661,642,159,158,160,889,887,890,888,891,28,976,977,981,929,931,946,839,841,843,74,76,70,77,87,88,847,848,893,897,898,1002,1003,466,474,475,791,792,468,470,479,482,489,491,812,995,972,967,968,1004,1005,973,974,966,969,970,971,427,428,536,541,42,118,47,99,103,112,113,122,121,123,124,154,155,129,130,131,132,133,134,135,22,44,119,59,24,34,29,35,79,115,510,509,511,512,513,626,627,535,532,533,534,539,537,538,540,542,543,544,196,197,188,189,190,195,203,207,204,205,198,206,194,191,192,193,201,199,200,202,208,209,210,255,251,252,253,254,30,32,107,108,858,859,864,879,913,834,886,849,850,851,855,831,829,832,870,835,830,833,836,860,862,861,863,871,865,881,882,883,884,867,866,869,868,872,873,874,875,876,877,878,880,911,903,900,899,902,901,904,905,906,907,908,909,910,912,45,120,98,102,25,31,109,26,33,46,110,111,176,175,177,178,423,424,669,668,670,671,672,179,180,181,183,186,182,184,185,187,250,272,267,273,382,287,268,274,288,389,369,351,354,355,350,364,357,363,365,401,460,438,445,446,383,425,769,770,776,799,914,962,916,918,947,949,951,953,959,681,954,682,341,342,677,678,679,680,683,281,684,494,506,507,530,686,289,529,338,508,531,685,794,925,283,310,370,395,795,313,645,647,400,402,386,417,426,604,617,625,648,796,496,779,780,785,762,763,771,594,595,590,596,623,624,774,775,797,798,465,472,467,469,477,480,487,490,793,992,964,965,994,993,269,265,270,311,285,266,271,286,583,580,581,582,315,303,300,301,302,305,308,306,307,309,316,304,317,324,325,333,659,606,607,608,609,610,611,615,616,643,646,649,650,391,388,390,352,353,358,359,366,367,394,392,393,371,372,384,349,361,356,360,362,398,397,399,415,405,406,407,408,409,410,414,416,462,463,464,440,443,448,451,453,455,485,483,484,456,457,459,473,478,481,488,368,377,374,376,378,412,411,413,421,422,381,385,375,379,380,418,419,420,429,430,432,431,433,597,598,628,584,588,585,587,589,613,612,614,621,622,593,599,586,591,592,618,619,620,629,630,632,631,633,651,655,658,652,653,656,654,657,802,811,800,801,803,807,810,804,805,808,806,809].toList
private theorem list_ofFn_six_3kmy {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    List.ofFn (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) = [a0, a1, a2, a3, a4, a5] := by
  change List.ofFn (Fin.cons a0 (Fin.cons a1 (Fin.cons a2
    (Fin.cons a3 (Fin.cons a4 (Fin.cons a5 (Fin.elim0 : Fin 0 → α))))))) = _
  simp only [List.ofFn_cons, List.ofFn_zero]

private theorem children884_list_3kmy :
    List.ofFn children884 = [out878, out879, out880, out881, out882, out883] := by
  exact list_ofFn_six_3kmy out878 out879 out880 out881 out882 out883

private theorem children883_list_3kmy :
    List.ofFn children883 = [out864, out866, out869, out875, out876, out877] := by
  exact list_ofFn_six_3kmy out864 out866 out869 out875 out876 out877

private def linkedRows00_3kmy : List (List U) :=
  out878.map (fun vs => (29 : U) :: vs)
private def linkedKeys00_3kmy : List (Fin 1006) :=
  #[436,437,492,493,571,573,572,574,9,11,38,40,36,7,15,48,54,56,55,57,49,58,0,1,3,6,19,10,13,39,41,37,8,20,60,90,92,126,125,127,128,156,157,61,62,96,97,318,319,336,337,89,334,335,91,93,94,95,145,146,139,142,147,149,151,140,143,148,150,152,141,144,153,575,167,161,163,168,170,172,162,165,169,171,174,664,173,164,166,525,638,639,524,526,527,528,640,641,564,566,563,560,561,562,568,576,578,579,569,565,567,570,577,244,246,260,249,239,240,238,235,236,237,241,242,243,248,224,232,214,216,217,222,234,218,219,225,226,227,229,220,228,221,231,230,245,247,827,828,754,750,751,752,753,761,738,748,730,731,732,737,749,733,734,739,740,741,744,735,742,736,747,745,756,759,755,758,757,760,743,746,215,223,233,258,259].toList
private theorem linkedChunk00_3kmy :
    W160RouterFinal.links archived linkedRows00_3kmy linkedKeys00_3kmy = true := by
  decide +kernel

#print axioms linkedChunk00_3kmy

private def linkedRows01_3kmy : List (List U) :=
  out879.map (fun vs => (29 : U) :: vs)
private def linkedKeys01_3kmy : List (Fin 1006) :=
  #[723,724,957,961,725,345,346,348,706,716,698,699,700,705,717,262,263,726,727,277,280,517,522,554,721,722,275,261,264,291,296,297,298,292,299,548,550,549,551,556,558,340,347,519,523,552,553,555,701,702,707,708,709,712,703,710,704,715,713,728,729,824,825,826,276,278,279,786,787,788,781,782,789,764,765,767,772,665,666,667,673,498,499,502,503,504,500,501,505,518,520,521,674,675,676,691,718,719,720,818,820,821,819,822,823,915,963,917,919,948,950,952,955,960,692,956,693,343,344,687,688,689,690,694,282,695,495,514,515,546,697,290,545,339,516,547,696,813,926,284,312,373,396,814,314,660,662,403,404,387,434,435,605,634,637,663,815,497,783,784,790,766,768,773,601,602,600,603,635,636,777,778,816,817].toList
private theorem linkedChunk01_3kmy :
    W160RouterFinal.links archived linkedRows01_3kmy linkedKeys01_3kmy = true := by
  decide +kernel

#print axioms linkedChunk01_3kmy

private def linkedRows02_3kmy : List (List U) :=
  out880.map (fun vs => (29 : U) :: vs)
private def linkedKeys02_3kmy : List (Fin 1006) :=
  #[557,559,105,12,14,21,53,106,137,138,2,5,18,80,82,85,86,116,117,711,714,211,212,213,256,257,986,982,983,4,16,17,978,979,975,980,988,989,927,928,930,945,837,838,840,842,63,64,71,72,73,68,69,75,81,83,84,844,845,846,892,894,895,896,996,998,997,999,1000,1001,942,943,852,885,920,921,923,936,937,933,935,932,934,43,23,27,50,65,66,67,51,78,320,322,321,323,329,330,100,114,293,294,326,327,328,439,442,447,450,452,454,441,449,444,458,461,471,476,987,984,985,944,853,922,924,939,941,938,940,52,331,101,295,332,486,958,854,104,856,857,990,136,991,644,661,642,159,158,160,889,887,890,888,891,28,976,977,981,929,931,946,839,841,843,74,76,70,77,87,88,847,848,893,897,898,1002,1003].toList
private theorem linkedChunk02_3kmy :
    W160RouterFinal.links archived linkedRows02_3kmy linkedKeys02_3kmy = true := by
  decide +kernel

#print axioms linkedChunk02_3kmy

private def linkedRows03_3kmy : List (List U) :=
  out881.map (fun vs => (29 : U) :: vs)
private def linkedKeys03_3kmy : List (Fin 1006) :=
  #[466,474,475,791,792,468,470,479,482,489,491,812].toList
private theorem linkedChunk03_3kmy :
    W160RouterFinal.links archived linkedRows03_3kmy linkedKeys03_3kmy = true := by
  decide +kernel

#print axioms linkedChunk03_3kmy

private def linkedRows04_3kmy : List (List U) :=
  out882.map (fun vs => (29 : U) :: vs)
private def linkedKeys04_3kmy : List (Fin 1006) :=
  #[995,972,967,968,1004,1005,973,974,966,969,970,971].toList
private theorem linkedChunk04_3kmy :
    W160RouterFinal.links archived linkedRows04_3kmy linkedKeys04_3kmy = true := by
  decide +kernel

#print axioms linkedChunk04_3kmy

private def linkedRows05_3kmy : List (List U) :=
  out864.map (fun vs => (29 : U) :: (30 : U) :: vs)
private def linkedKeys05_3kmy : List (Fin 1006) :=
  #[427,428,536,541,42,118,47,99,103,112,113,122,121,123,124,154,155,129,130,131,132,133,134,135,22,44,119,59,24,34,29,35,79,115,510,509,511,512,513,626,627,535,532,533,534,539,537,538,540,542,543,544,196,197,188,189,190,195,203,207,204,205,198,206,194,191,192,193,201,199,200,202,208,209,210,255,251,252,253,254].toList
private theorem linkedChunk05_3kmy :
    W160RouterFinal.links archived linkedRows05_3kmy linkedKeys05_3kmy = true := by
  decide +kernel

#print axioms linkedChunk05_3kmy

private def linkedRows06_3kmy : List (List U) :=
  out866.map (fun vs => (29 : U) :: (30 : U) :: vs)
private def linkedKeys06_3kmy : List (Fin 1006) :=
  #[30,32,107,108,858,859,864,879,913,834,886,849,850,851,855,831,829,832,870,835,830,833,836,860,862,861,863,871,865,881,882,883,884,867,866,869,868,872,873,874,875,876,877,878,880,911,903,900,899,902,901,904,905,906,907,908,909,910,912,45,120,98,102,25,31,109,26,33,46,110,111,176,175,177,178,423,424,669,668,670,671,672,179,180,181,183,186,182,184,185,187,250,272,267,273,382,287,268,274,288,389,369,351,354,355,350,364,357,363,365,401,460,438,445,446,383,425,769,770,776,799].toList
private theorem linkedChunk06_3kmy :
    W160RouterFinal.links archived linkedRows06_3kmy linkedKeys06_3kmy = true := by
  decide +kernel

#print axioms linkedChunk06_3kmy

private def linkedRows07_3kmy : List (List U) :=
  out869.map (fun vs => (29 : U) :: (30 : U) :: vs)
private def linkedKeys07_3kmy : List (Fin 1006) :=
  #[914,962,916,918,947,949,951,953,959,681,954,682,341,342,677,678,679,680,683,281,684,494,506,507,530,686,289,529,338,508,531,685,794,925,283,310,370,395,795,313,645,647,400,402,386,417,426,604,617,625,648,796,496,779,780,785,762,763,771,594,595,590,596,623,624,774,775,797,798].toList
private theorem linkedChunk07_3kmy :
    W160RouterFinal.links archived linkedRows07_3kmy linkedKeys07_3kmy = true := by
  decide +kernel

#print axioms linkedChunk07_3kmy

private def linkedRows08_3kmy : List (List U) :=
  out875.map (fun vs => (29 : U) :: (30 : U) :: vs)
private def linkedKeys08_3kmy : List (Fin 1006) :=
  #[465,472,467,469,477,480,487,490,793].toList
private theorem linkedChunk08_3kmy :
    W160RouterFinal.links archived linkedRows08_3kmy linkedKeys08_3kmy = true := by
  decide +kernel

#print axioms linkedChunk08_3kmy

private def linkedRows09_3kmy : List (List U) :=
  out876.map (fun vs => (29 : U) :: (30 : U) :: vs)
private def linkedKeys09_3kmy : List (Fin 1006) :=
  #[992,964,965,994,993].toList
private theorem linkedChunk09_3kmy :
    W160RouterFinal.links archived linkedRows09_3kmy linkedKeys09_3kmy = true := by
  decide +kernel

#print axioms linkedChunk09_3kmy

private def linkedRows10_3kmy : List (List U) :=
  out877.map (fun vs => (29 : U) :: (30 : U) :: vs)
private def linkedKeys10_3kmy : List (Fin 1006) :=
  #[269,265,270,311,285,266,271,286,583,580,581,582,315,303,300,301,302,305,308,306,307,309,316,304,317,324,325,333,659,606,607,608,609,610,611,615,616,643,646,649,650,391,388,390,352,353,358,359,366,367,394,392,393,371,372,384,349,361,356,360,362,398,397,399,415,405,406,407,408,409,410,414,416,462,463,464,440,443,448,451,453,455,485,483,484,456,457,459,473,478,481,488,368,377,374,376,378,412,411,413,421,422,381,385,375,379,380,418,419,420,429,430,432,431,433,597,598,628,584,588,585,587,589,613,612,614,621,622,593,599,586,591,592,618,619,620,629,630,632,631,633,651,655,658,652,653,656,654,657,802,811,800,801,803,807,810,804,805,808,806,809].toList
private theorem linkedChunk10_3kmy :
    W160RouterFinal.links archived linkedRows10_3kmy linkedKeys10_3kmy = true := by
  decide +kernel

#print axioms linkedChunk10_3kmy

private theorem assignments_chunks_3kmy :
    assignments =
      linkedKeys00_3kmy ++
      linkedKeys01_3kmy ++
      linkedKeys02_3kmy ++
      linkedKeys03_3kmy ++
      linkedKeys04_3kmy ++
      linkedKeys05_3kmy ++
      linkedKeys06_3kmy ++
      linkedKeys07_3kmy ++
      linkedKeys08_3kmy ++
      linkedKeys09_3kmy ++
      linkedKeys10_3kmy := by
  rfl

private theorem out884_chunks_3kmy :
    out884 =
      linkedRows00_3kmy ++
      linkedRows01_3kmy ++
      linkedRows02_3kmy ++
      linkedRows03_3kmy ++
      linkedRows04_3kmy ++
      linkedRows05_3kmy ++
      linkedRows06_3kmy ++
      linkedRows07_3kmy ++
      linkedRows08_3kmy ++
      linkedRows09_3kmy ++
      linkedRows10_3kmy := by
  have htop :
      out884 =
        out878.map (List.cons (29 : U)) ++ out879.map (List.cons (29 : U)) ++
        out880.map (List.cons (29 : U)) ++ out881.map (List.cons (29 : U)) ++
        out882.map (List.cons (29 : U)) ++ out883.map (List.cons (29 : U)) := by
    unfold out884 output
    rw [children884_list_3kmy]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
  have hlast :
      out883 =
        out864.map (List.cons (30 : U)) ++ out866.map (List.cons (30 : U)) ++
        out869.map (List.cons (30 : U)) ++ out875.map (List.cons (30 : U)) ++
        out876.map (List.cons (30 : U)) ++ out877.map (List.cons (30 : U)) := by
    unfold out883 output
    rw [children883_list_3kmy]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
  unfold linkedRows00_3kmy linkedRows01_3kmy linkedRows02_3kmy linkedRows03_3kmy linkedRows04_3kmy linkedRows05_3kmy linkedRows06_3kmy linkedRows07_3kmy linkedRows08_3kmy linkedRows09_3kmy linkedRows10_3kmy
  rw [htop, hlast]
  simp only [List.map_append, List.map_map]

theorem linked : W160RouterFinal.links archived out884 assignments = true := by
  rw [out884_chunks_3kmy, assignments_chunks_3kmy]
  exact (W160RouterFinal.links_append archived linkedChunk00_3kmy
    (W160RouterFinal.links_append archived linkedChunk01_3kmy
    (W160RouterFinal.links_append archived linkedChunk02_3kmy
    (W160RouterFinal.links_append archived linkedChunk03_3kmy
    (W160RouterFinal.links_append archived linkedChunk04_3kmy
    (W160RouterFinal.links_append archived linkedChunk05_3kmy
    (W160RouterFinal.links_append archived linkedChunk06_3kmy
    (W160RouterFinal.links_append archived linkedChunk07_3kmy
    (W160RouterFinal.links_append archived linkedChunk08_3kmy
    (W160RouterFinal.links_append archived linkedChunk09_3kmy
    linkedChunk10_3kmy))))))))))

theorem heavy_mesh (w : X → ℝ) (hr : good w) (hw : (∑ x, w x) = 1) :
    ∃ k : Fin 1006, W160Subdivision.Covers (fun j x => (vertices (archived k j) x : ℝ)/60) w := by
  exact W160RouterFinal.finish vertices archived vertex_mass linked w hw (cover884 w (topSpan w) hr)
end W160ConcreteFan

#print axioms W160ConcreteFan.heavy_mesh
