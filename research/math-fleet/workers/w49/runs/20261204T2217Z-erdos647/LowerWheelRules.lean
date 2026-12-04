module

public import SizeAwareWheelCover
public import Mathlib.Tactic.NormNum.Prime

/-! A proof-carrying prime rule keeps primality and coprimality outside the
    large numeral calculation. Every retained row still computes its inverse
    test, its size condition, and the complete periodic bit mask. -/

@[expose] public section
namespace W49.LowerWheelCover

structure Rule where
  p : ℕ
  inv : ℕ
  prime : p.Prime
  cop : Nat.Coprime 360360 p

def rawMask (start width : ℕ) (r : Rule) : ℕ :=
  W49.WheelCover.tile r.p
    (W49.WheelCover.rowBits r.p r.inv (W49.SizeAwareWheelCover.safeShifts start r.p))
    ((width / r.p + 3).log2 + 1) >>> (start % r.p)

def rawUnion (start width : ℕ) : List Rule → ℕ
  | [] => 0
  | r :: rs => rawMask start width r ||| rawUnion start width rs

private theorem mask_agrees (r : Rule) (start width : ℕ) :
    rawMask start width r = W49.SizeAwareWheelCover.primeMask start width (r.p, r.inv) := by
  have valid : r.p.Prime ∧ Nat.Coprime 360360 r.p := ⟨r.prime, r.cop⟩
  simp only [rawMask, W49.SizeAwareWheelCover.primeMask, if_pos valid]

private theorem union_agrees (start width : ℕ) (rs : List Rule) :
    rawUnion start width rs =
      W49.SizeAwareWheelCover.unionMask start width (rs.map fun r => (r.p, r.inv)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [rawUnion, List.map_cons, W49.SizeAwareWheelCover.unionMask, mask_agrees, ih]

def Excludes (lo hi : ℕ) : Prop :=
  ∀ t : ℕ, lo ≤ t → t < hi → ¬ W49.FrontierWheelMath.Good (360360*t)

theorem excludes_block (start width : ℕ) (rs : List Rule)
    (mask : rawUnion start width rs % 2^width = 2^width-1) : Excludes start (start+width) := by
  intro t hlo hhi
  have agree := union_agrees start width rs
  rw [agree] at mask
  have h := W49.SizeAwareWheelCover.covered (rs.map fun r => (r.p, r.inv)) mask (t-start) (by omega)
  have eq : start + (t-start) = t := by omega
  rwa [eq] at h

theorem join {a b c : ℕ} (left : Excludes a b) (right : Excludes b c) : Excludes a c := by
  intro t hlo hhi
  by_cases cut : t < b
  · exact left t hlo cut
  · exact right t (by omega) hhi


def r17 : Rule := ⟨17, 14, by norm_num, by decide⟩
def r19 : Rule := ⟨19, 16, by norm_num, by decide⟩
def r23 : Rule := ⟨23, 17, by norm_num, by decide⟩
def r29 : Rule := ⟨29, 5, by norm_num, by decide⟩
def r31 : Rule := ⟨31, 2, by norm_num, by decide⟩
def r37 : Rule := ⟨37, 24, by norm_num, by decide⟩
def r41 : Rule := ⟨41, 15, by norm_num, by decide⟩
def r43 : Rule := ⟨43, 28, by norm_num, by decide⟩
def r47 : Rule := ⟨47, 30, by norm_num, by decide⟩
def r53 : Rule := ⟨53, 49, by norm_num, by decide⟩
def r59 : Rule := ⟨59, 54, by norm_num, by decide⟩
def r61 : Rule := ⟨61, 37, by norm_num, by decide⟩
def r67 : Rule := ⟨67, 2, by norm_num, by decide⟩
def r71 : Rule := ⟨71, 69, by norm_num, by decide⟩
def r73 : Rule := ⟨73, 16, by norm_num, by decide⟩
def r79 : Rule := ⟨79, 27, by norm_num, by decide⟩
def r83 : Rule := ⟨83, 67, by norm_num, by decide⟩
def r89 : Rule := ⟨89, 88, by norm_num, by decide⟩
def r97 : Rule := ⟨97, 39, by norm_num, by decide⟩
def r101 : Rule := ⟨101, 63, by norm_num, by decide⟩
def r103 : Rule := ⟨103, 64, by norm_num, by decide⟩
def r107 : Rule := ⟨107, 20, by norm_num, by decide⟩
def r109 : Rule := ⟨109, 91, by norm_num, by decide⟩
def r113 : Rule := ⟨113, 38, by norm_num, by decide⟩
def r127 : Rule := ⟨127, 25, by norm_num, by decide⟩
def r131 : Rule := ⟨131, 106, by norm_num, by decide⟩
def r137 : Rule := ⟨137, 74, by norm_num, by decide⟩
def r139 : Rule := ⟨139, 56, by norm_num, by decide⟩
def r149 : Rule := ⟨149, 128, by norm_num, by decide⟩
def r151 : Rule := ⟨151, 100, by norm_num, by decide⟩
def r157 : Rule := ⟨157, 7, by norm_num, by decide⟩
def r163 : Rule := ⟨163, 79, by norm_num, by decide⟩
def r167 : Rule := ⟨167, 122, by norm_num, by decide⟩
def r173 : Rule := ⟨173, 1, by norm_num, by decide⟩
def r179 : Rule := ⟨179, 38, by norm_num, by decide⟩
def r181 : Rule := ⟨181, 148, by norm_num, by decide⟩
def r191 : Rule := ⟨191, 67, by norm_num, by decide⟩
def r193 : Rule := ⟨193, 20, by norm_num, by decide⟩
def r197 : Rule := ⟨197, 109, by norm_num, by decide⟩
def r199 : Rule := ⟨199, 48, by norm_num, by decide⟩
def r211 : Rule := ⟨211, 113, by norm_num, by decide⟩
def r223 : Rule := ⟨223, 195, by norm_num, by decide⟩
def r227 : Rule := ⟨227, 45, by norm_num, by decide⟩
def r229 : Rule := ⟨229, 221, by norm_num, by decide⟩
def r233 : Rule := ⟨233, 64, by norm_num, by decide⟩
def r239 : Rule := ⟨239, 216, by norm_num, by decide⟩
def r241 : Rule := ⟨241, 89, by norm_num, by decide⟩
def r251 : Rule := ⟨251, 142, by norm_num, by decide⟩
def r257 : Rule := ⟨257, 95, by norm_num, by decide⟩
def r263 : Rule := ⟨263, 121, by norm_num, by decide⟩
def r269 : Rule := ⟨269, 78, by norm_num, by decide⟩
def r271 : Rule := ⟨271, 120, by norm_num, by decide⟩
def r277 : Rule := ⟨277, 114, by norm_num, by decide⟩
def r281 : Rule := ⟨281, 231, by norm_num, by decide⟩
def r283 : Rule := ⟨283, 269, by norm_num, by decide⟩
def r293 : Rule := ⟨293, 166, by norm_num, by decide⟩
def r307 : Rule := ⟨307, 217, by norm_num, by decide⟩
def r311 : Rule := ⟨311, 304, by norm_num, by decide⟩
def r313 : Rule := ⟨313, 71, by norm_num, by decide⟩
def r317 : Rule := ⟨317, 147, by norm_num, by decide⟩
def r331 : Rule := ⟨331, 224, by norm_num, by decide⟩
def r337 : Rule := ⟨337, 63, by norm_num, by decide⟩
def r347 : Rule := ⟨347, 2, by norm_num, by decide⟩
def r349 : Rule := ⟨349, 20, by norm_num, by decide⟩
def r353 : Rule := ⟨353, 333, by norm_num, by decide⟩
def r359 : Rule := ⟨359, 222, by norm_num, by decide⟩
def r367 : Rule := ⟨367, 313, by norm_num, by decide⟩
def r373 : Rule := ⟨373, 151, by norm_num, by decide⟩
def r379 : Rule := ⟨379, 368, by norm_num, by decide⟩
def r383 : Rule := ⟨383, 285, by norm_num, by decide⟩
def r389 : Rule := ⟨389, 8, by norm_num, by decide⟩
def r397 : Rule := ⟨397, 154, by norm_num, by decide⟩
def r401 : Rule := ⟨401, 75, by norm_num, by decide⟩
def r409 : Rule := ⟨409, 66, by norm_num, by decide⟩
def r419 : Rule := ⟨419, 21, by norm_num, by decide⟩
def r421 : Rule := ⟨421, 342, by norm_num, by decide⟩
def r431 : Rule := ⟨431, 49, by norm_num, by decide⟩
def r433 : Rule := ⟨433, 229, by norm_num, by decide⟩
def r439 : Rule := ⟨439, 186, by norm_num, by decide⟩
def r443 : Rule := ⟨443, 108, by norm_num, by decide⟩
def r449 : Rule := ⟨449, 12, by norm_num, by decide⟩
def r457 : Rule := ⟨457, 118, by norm_num, by decide⟩
def r461 : Rule := ⟨461, 224, by norm_num, by decide⟩
def r463 : Rule := ⟨463, 111, by norm_num, by decide⟩
def r467 : Rule := ⟨467, 168, by norm_num, by decide⟩
def r479 : Rule := ⟨479, 104, by norm_num, by decide⟩
def r487 : Rule := ⟨487, 73, by norm_num, by decide⟩
def r491 : Rule := ⟨491, 361, by norm_num, by decide⟩
def r499 : Rule := ⟨499, 213, by norm_num, by decide⟩
def r503 : Rule := ⟨503, 382, by norm_num, by decide⟩
def r509 : Rule := ⟨509, 212, by norm_num, by decide⟩
def r521 : Rule := ⟨521, 209, by norm_num, by decide⟩
def r523 : Rule := ⟨523, 161, by norm_num, by decide⟩
def r541 : Rule := ⟨541, 531, by norm_num, by decide⟩
def r547 : Rule := ⟨547, 334, by norm_num, by decide⟩
def r557 : Rule := ⟨557, 469, by norm_num, by decide⟩
def r563 : Rule := ⟨563, 183, by norm_num, by decide⟩
def r569 : Rule := ⟨569, 199, by norm_num, by decide⟩
def r571 : Rule := ⟨571, 271, by norm_num, by decide⟩
def r577 : Rule := ⟨577, 442, by norm_num, by decide⟩
def r587 : Rule := ⟨587, 253, by norm_num, by decide⟩
def r593 : Rule := ⟨593, 29, by norm_num, by decide⟩
def r599 : Rule := ⟨599, 375, by norm_num, by decide⟩
def r601 : Rule := ⟨601, 303, by norm_num, by decide⟩
def r607 : Rule := ⟨607, 187, by norm_num, by decide⟩
def r613 : Rule := ⟨613, 270, by norm_num, by decide⟩
def r617 : Rule := ⟨617, 135, by norm_num, by decide⟩
def r619 : Rule := ⟨619, 176, by norm_num, by decide⟩
def r631 : Rule := ⟨631, 246, by norm_num, by decide⟩
def r641 : Rule := ⟨641, 201, by norm_num, by decide⟩
def r643 : Rule := ⟨643, 581, by norm_num, by decide⟩
def r647 : Rule := ⟨647, 34, by norm_num, by decide⟩
def r653 : Rule := ⟨653, 34, by norm_num, by decide⟩
def r659 : Rule := ⟨659, 624, by norm_num, by decide⟩
def r661 : Rule := ⟨661, 23, by norm_num, by decide⟩
def r673 : Rule := ⟨673, 470, by norm_num, by decide⟩
def r677 : Rule := ⟨677, 38, by norm_num, by decide⟩
def r683 : Rule := ⟨683, 401, by norm_num, by decide⟩
def r691 : Rule := ⟨691, 99, by norm_num, by decide⟩
def r701 : Rule := ⟨701, 381, by norm_num, by decide⟩
def r709 : Rule := ⟨709, 132, by norm_num, by decide⟩
def r719 : Rule := ⟨719, 51, by norm_num, by decide⟩
def r727 : Rule := ⟨727, 47, by norm_num, by decide⟩
def r733 : Rule := ⟨733, 162, by norm_num, by decide⟩
def r739 : Rule := ⟨739, 595, by norm_num, by decide⟩
def r751 : Rule := ⟨751, 194, by norm_num, by decide⟩
def r757 : Rule := ⟨757, 730, by norm_num, by decide⟩
def r761 : Rule := ⟨761, 359, by norm_num, by decide⟩
def r769 : Rule := ⟨769, 373, by norm_num, by decide⟩
def r773 : Rule := ⟨773, 49, by norm_num, by decide⟩
def r787 : Rule := ⟨787, 485, by norm_num, by decide⟩
def r797 : Rule := ⟨797, 213, by norm_num, by decide⟩
def r809 : Rule := ⟨809, 572, by norm_num, by decide⟩
def r811 : Rule := ⟨811, 191, by norm_num, by decide⟩
def r821 : Rule := ⟨821, 654, by norm_num, by decide⟩
def r827 : Rule := ⟨827, 433, by norm_num, by decide⟩
def r829 : Rule := ⟨829, 13, by norm_num, by decide⟩
def r853 : Rule := ⟨853, 643, by norm_num, by decide⟩
def r857 : Rule := ⟨857, 504, by norm_num, by decide⟩
def r859 : Rule := ⟨859, 407, by norm_num, by decide⟩
def r863 : Rule := ⟨863, 833, by norm_num, by decide⟩
def r877 : Rule := ⟨877, 252, by norm_num, by decide⟩
def r881 : Rule := ⟨881, 540, by norm_num, by decide⟩
def r883 : Rule := ⟨883, 46, by norm_num, by decide⟩
def r887 : Rule := ⟨887, 41, by norm_num, by decide⟩
def r911 : Rule := ⟨911, 467, by norm_num, by decide⟩
def r919 : Rule := ⟨919, 599, by norm_num, by decide⟩
def r929 : Rule := ⟨929, 414, by norm_num, by decide⟩
def r941 : Rule := ⟨941, 372, by norm_num, by decide⟩
def r947 : Rule := ⟨947, 411, by norm_num, by decide⟩
def r953 : Rule := ⟨953, 416, by norm_num, by decide⟩
def r967 : Rule := ⟨967, 409, by norm_num, by decide⟩
def r971 : Rule := ⟨971, 204, by norm_num, by decide⟩
def r977 : Rule := ⟨977, 530, by norm_num, by decide⟩
def r997 : Rule := ⟨997, 988, by norm_num, by decide⟩
def r1009 : Rule := ⟨1009, 858, by norm_num, by decide⟩
def r1013 : Rule := ⟨1013, 412, by norm_num, by decide⟩
def r1021 : Rule := ⟨1021, 366, by norm_num, by decide⟩
def r1031 : Rule := ⟨1031, 465, by norm_num, by decide⟩
def r1033 : Rule := ⟨1033, 579, by norm_num, by decide⟩
def r1039 : Rule := ⟨1039, 6, by norm_num, by decide⟩
def r1063 : Rule := ⟨1063, 709, by norm_num, by decide⟩
def r1069 : Rule := ⟨1069, 10, by norm_num, by decide⟩
def r1091 : Rule := ⟨1091, 162, by norm_num, by decide⟩
def r1093 : Rule := ⟨1093, 520, by norm_num, by decide⟩
def r1097 : Rule := ⟨1097, 853, by norm_num, by decide⟩
def r1103 : Rule := ⟨1103, 780, by norm_num, by decide⟩
def r1163 : Rule := ⟨1163, 732, by norm_num, by decide⟩
def r1181 : Rule := ⟨1181, 1021, by norm_num, by decide⟩
def r1187 : Rule := ⟨1187, 1097, by norm_num, by decide⟩
def r1193 : Rule := ⟨1193, 661, by norm_num, by decide⟩
def r1201 : Rule := ⟨1201, 1181, by norm_num, by decide⟩
def r1217 : Rule := ⟨1217, 599, by norm_num, by decide⟩
def r1223 : Rule := ⟨1223, 682, by norm_num, by decide⟩
def r1231 : Rule := ⟨1231, 343, by norm_num, by decide⟩
def r1249 : Rule := ⟨1249, 877, by norm_num, by decide⟩
def r1279 : Rule := ⟨1279, 366, by norm_num, by decide⟩
def r1283 : Rule := ⟨1283, 244, by norm_num, by decide⟩
def r1291 : Rule := ⟨1291, 151, by norm_num, by decide⟩
def r1297 : Rule := ⟨1297, 1127, by norm_num, by decide⟩
def r1301 : Rule := ⟨1301, 153, by norm_num, by decide⟩
def r1319 : Rule := ⟨1319, 889, by norm_num, by decide⟩
def r1367 : Rule := ⟨1367, 1178, by norm_num, by decide⟩
def r1381 : Rule := ⟨1381, 1040, by norm_num, by decide⟩
def r1399 : Rule := ⟨1399, 637, by norm_num, by decide⟩
def r1409 : Rule := ⟨1409, 299, by norm_num, by decide⟩
def r1423 : Rule := ⟨1423, 217, by norm_num, by decide⟩
def r1429 : Rule := ⟨1429, 947, by norm_num, by decide⟩
def r1433 : Rule := ⟨1433, 1306, by norm_num, by decide⟩
def r1471 : Rule := ⟨1471, 42, by norm_num, by decide⟩
def r1481 : Rule := ⟨1481, 385, by norm_num, by decide⟩
def r1493 : Rule := ⟨1493, 1261, by norm_num, by decide⟩
def r1543 : Rule := ⟨1543, 1321, by norm_num, by decide⟩
def r1553 : Rule := ⟨1553, 364, by norm_num, by decide⟩
def r1559 : Rule := ⟨1559, 27, by norm_num, by decide⟩
def r1663 : Rule := ⟨1663, 371, by norm_num, by decide⟩
def r1693 : Rule := ⟨1693, 1659, by norm_num, by decide⟩
def r1753 : Rule := ⟨1753, 895, by norm_num, by decide⟩
def r1759 : Rule := ⟨1759, 1003, by norm_num, by decide⟩
def r1801 : Rule := ⟨1801, 439, by norm_num, by decide⟩
def r2003 : Rule := ⟨2003, 523, by norm_num, by decide⟩
def r2011 : Rule := ⟨2011, 1975, by norm_num, by decide⟩
def r2029 : Rule := ⟨2029, 296, by norm_num, by decide⟩
def r2063 : Rule := ⟨2063, 1790, by norm_num, by decide⟩
def r2141 : Rule := ⟨2141, 137, by norm_num, by decide⟩
def r2207 : Rule := ⟨2207, 1444, by norm_num, by decide⟩
def r2237 : Rule := ⟨2237, 1675, by norm_num, by decide⟩
def r2273 : Rule := ⟨2273, 1600, by norm_num, by decide⟩
def r2293 : Rule := ⟨2293, 2095, by norm_num, by decide⟩
def r2393 : Rule := ⟨2393, 1855, by norm_num, by decide⟩
def r2437 : Rule := ⟨2437, 964, by norm_num, by decide⟩
def r2477 : Rule := ⟨2477, 968, by norm_num, by decide⟩
def r2803 : Rule := ⟨2803, 763, by norm_num, by decide⟩
def r2837 : Rule := ⟨2837, 2744, by norm_num, by decide⟩
def r2887 : Rule := ⟨2887, 2119, by norm_num, by decide⟩
def r3257 : Rule := ⟨3257, 307, by norm_num, by decide⟩
def r3259 : Rule := ⟨3259, 664, by norm_num, by decide⟩
def r3433 : Rule := ⟨3433, 2681, by norm_num, by decide⟩
def r3469 : Rule := ⟨3469, 2977, by norm_num, by decide⟩
def r3527 : Rule := ⟨3527, 809, by norm_num, by decide⟩
def r3539 : Rule := ⟨3539, 1403, by norm_num, by decide⟩
def r3967 : Rule := ⟨3967, 3201, by norm_num, by decide⟩
def r4049 : Rule := ⟨4049, 4048, by norm_num, by decide⟩
def r4337 : Rule := ⟨4337, 1271, by norm_num, by decide⟩
def r4919 : Rule := ⟨4919, 1507, by norm_num, by decide⟩
def r5531 : Rule := ⟨5531, 5459, by norm_num, by decide⟩
def r6553 : Rule := ⟨6553, 834, by norm_num, by decide⟩
def r7459 : Rule := ⟨7459, 3015, by norm_num, by decide⟩
def r8719 : Rule := ⟨8719, 7457, by norm_num, by decide⟩
def r9013 : Rule := ⟨9013, 8844, by norm_num, by decide⟩
def r11087 : Rule := ⟨11087, 2388, by norm_num, by decide⟩
def r18973 : Rule := ⟨18973, 14043, by norm_num, by decide⟩
def r31891 : Rule := ⟨31891, 6916, by norm_num, by decide⟩
def r54829 : Rule := ⟨54829, 6392, by norm_num, by decide⟩

#print axioms excludes_block
end W49.LowerWheelCover
