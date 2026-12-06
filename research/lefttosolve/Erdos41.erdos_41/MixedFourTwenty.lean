module
prelude
public import MixedFourTwentyData

@[expose] public section
namespace Erdos41.MixedFourTwenty
open MixedFourLinearCertificate
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private theorem site1 (f : Nat → Int) (law : Preserves f) : f 1 = f 0 + 6 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-2,5,10,0,5,-10,14,-5,12,-7,-5,2,-2,2,0,0,0] 1
    [17,-23,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site2 (f : Nat → Int) (law : Preserves f) : f 2 = f 0 + 14 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-5,12,24,0,12,-24,34,-12,29,-17,-12,5,-5,5,0,0,0] 1
    [41,-56,1,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site3 (f : Nat → Int) (law : Preserves f) : f 3 = f 0 + 23 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-8,20,40,0,20,-40,56,-20,48,-28,-20,8,-8,8,0,0,0] 1
    [68,-92,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site4 (f : Nat → Int) (law : Preserves f) : f 4 = f 0 + 47 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-16,41,82,0,41,-82,115,-40,98,-57,-41,16,-16,16,0,0,0] 1
    [140,-188,0,47,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site5 (f : Nat → Int) (law : Preserves f) : f 5 = f 0 + 68 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-23,59,118,0,59,-118,166,-58,142,-82,-59,23,-23,23,0,0,0] 1
    [203,-272,0,68,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site6 (f : Nat → Int) (law : Preserves f) : f 6 = f 0 + 120 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-39,104,208,0,105,-208,293,-102,250,-145,-105,40,-40,40,0,0,0] 1
    [359,-480,0,120,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site7 (f : Nat → Int) (law : Preserves f) : f 7 = f 0 + 252 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-81,218,437,0,220,-436,615,-214,525,-304,-221,84,-84,84,0,0,0] 1
    [755,-1008,0,252,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site8 (f : Nat → Int) (law : Preserves f) : f 8 = f 0 + 324 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-104,280,562,0,283,-561,791,-275,675,-391,-284,108,-108,108,0,0,0] 1
    [971,-1296,0,324,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site9 (f : Nat → Int) (law : Preserves f) : f 9 = f 0 + 540 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-173,467,937,1,472,-936,1319,-458,1125,-652,-473,180,-180,180,0,0,0] 1
    [1619,-2160,0,540,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site11 (f : Nat → Int) (law : Preserves f) : f 11 = f 10 + 615 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-196,532,1067,1,538,-1066,1502,-521,1281,-742,-539,205,-205,205,0,0,0] 1
    [1845,-2460,0,615,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site12 (f : Nat → Int) (law : Preserves f) : f 12 = f 10 + 1086 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-346,939,1884,2,950,-1882,2652,-920,2262,-1310,-952,362,-362,362,0,0,0] 1
    [3258,-4344,0,1086,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site13 (f : Nat → Int) (law : Preserves f) : f 13 = f 10 + 1782 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-568,1541,3092,3,1559,-3088,4352,-1510,3712,-2150,-1562,594,-594,594,0,0,0] 1
    [5346,-7128,0,1782,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site14 (f : Nat → Int) (law : Preserves f) : f 14 = f 10 + 2187 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-697,1891,3794,4,1913,-3790,5341,-1853,4555,-2638,-1917,729,-729,729,0,0,0] 1
    [6561,-8748,0,2187,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site15 (f : Nat → Int) (law : Preserves f) : f 15 = f 10 + 2805 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-894,2426,4867,5,2454,-4862,6851,-2377,5843,-3384,-2459,934,-935,935,0,0,0] 1
    [8415,-11220,0,2805,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site16 (f : Nat → Int) (law : Preserves f) : f 16 = f 10 + 3919 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-1250,3389,6799,7,3428,-6792,9571,-3321,8163,-4728,-3435,1306,-1306,1307,0,0,0] 1
    [11757,-15676,0,3919,0,0,0,0,0,0,-1,0,0,0,0,0,1,0,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site17 (f : Nat → Int) (law : Preserves f) : f 17 = f 10 + 4645 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-1482,4018,8061,8,4064,-8052,11346,-3937,9677,-5605,-4072,1548,-1549,1549,1,0,0] 1
    [13935,-18580,0,4645,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site18 (f : Nat → Int) (law : Preserves f) : f 18 = f 10 + 5641 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-1799,4879,9788,10,4935,-9778,13778,-4781,11751,-6806,-4945,1879,-1881,1881,0,1,0] 1
    [16923,-22564,0,5641,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

private theorem site19 (f : Nat → Int) (law : Preserves f) : f 19 = f 10 + 6885 * (4*(f 1-f 0)-(f 3-f 0)) := by
  have h := follows f 0 collisions (kills f law) [-2197,5955,11947,12,6023,-11934,16816,-5835,14342,-8307,-6035,2295,-2296,2296,1,0,1] 1
    [20655,-27540,0,6885,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,1] (by decide +kernel) (by decide +kernel)
  simp [evaluate] at h
  omega

/-- Every integer deformation has one integral slope shared by both colors.
The slope formula is the Bezout identity 1=4·6−23 within the first block. -/
theorem affine (f : Nat → Int) (law : Preserves f) :
    ∀ i, i<20 → f i = f (if i<10 then 0 else 10) +
      ((sites[i]! : Int)-(sites[if i<10 then 0 else 10]! : Int)) *
      (4*(f 1-f 0)-(f 3-f 0)) := by
  intro i bound
  match i with
  | 0 => simp [sites]
  | 1 => exact site1 f law
  | 2 => exact site2 f law
  | 3 => exact site3 f law
  | 4 => exact site4 f law
  | 5 => exact site5 f law
  | 6 => exact site6 f law
  | 7 => exact site7 f law
  | 8 => exact site8 f law
  | 9 => exact site9 f law
  | 10 => simp [sites]
  | 11 => exact site11 f law
  | 12 => exact site12 f law
  | 13 => exact site13 f law
  | 14 => exact site14 f law
  | 15 => exact site15 f law
  | 16 => exact site16 f law
  | 17 => exact site17 f law
  | 18 => exact site18 f law
  | 19 => exact site19 f law
  | i+20 => omega

end Erdos41.MixedFourTwenty

#print axioms Erdos41.MixedFourTwenty.affine
