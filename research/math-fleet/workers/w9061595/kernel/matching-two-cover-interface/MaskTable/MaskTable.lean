import EnumCodes

namespace E19Enum.MaskTable

def masks : Array Nat := #[
  1027, 2053, 4105, 8209, 16417, 32833, 65665, 131329,
  262657, 524294, 1048586, 2097170, 4194338, 8388674, 16777346, 33554690,
  67109378, 134217740, 268435476, 536870948, 1073741892, 2147483780, 4294967556, 8589935108,
  17179869208, 34359738408, 68719476808, 137438953608, 274877907208, 549755814408, 1099511627824, 2199023255632,
  4398046511248, 8796093022480, 17592186044944, 35184372088928, 70368744177824, 140737488355616, 281474976711200, 562949953421504,
  1125899906842944, 2251799813685824, 4503599627370880, 9007199254741632, 18014398509482752, 527360, 1053696, 2106368,
  4211712, 8422400, 16843776, 33686528, 67372032, 134223872, 268445696, 536889344,
  1073776640, 2147551232, 4295100416, 8590198784, 17179881472, 34359758848, 68719513600, 137439023104,
  274878042112, 549756080128, 1099511652352, 2199023296512, 4398046584832, 8796093161472, 17592186314752, 35184372137984,
  70368744259584, 140737488502784, 281474976989184, 562949953519616, 1125899907006464, 2251799813980160, 4503599627567104, 9007199255068672,
  18014398509875200, 135790592, 271056896, 541589504, 1082654720, 2164785152, 4329046016, 8657567744,
  17183014912, 34364981248, 68728913920, 137456779264, 274912509952, 549823971328, 1099517919232, 2199033741312,
  4398065385472, 8796128673792, 17592255250432, 35184384671744, 70368765149184, 140737526104064, 281475048013824, 562949978587136,
  1125899948785664, 2251799889182720, 4503599677702144, 9007199338627072, 18014398610145280, 17582522368, 35030827008, 69927436288,
  139720654848, 279307091968, 558479966208, 1100316934144, 2200365432832, 4400462430208, 8800656424960, 17601044414464,
  35185982701568, 70371428532224, 140742320193536, 281484103516160, 562953174646784, 1125905275551744, 2251809477361664, 4503606069821440,
  9007209992159232, 18014411394383872, 1151051235328, 2284922601472, 4552665333760, 9088150798336, 18159121727488, 35287451303936,
  70540542869504, 141046726000640, 282059092262912, 563156111851520, 1126243504226304, 2252418288975872, 4504011944230912, 9007886449508352,
  18015223143202816, 38482906972160, 75866302316544, 150633093005312, 300166674382848, 569547023187968, 1136895023120384, 2271591022985216,
  4516793766903808, 9029189487296512, 18040786788548608, 668503069687808, 1301821767286784, 2568459162484736, 4714705859903488, 9359042975629312,
  18436610974547968, 6192449487634432, 11821949021847552, 21392098230009856, 31525197391593472]

def get (t : Nat) : Nat := masks[t]?.getD 0

def window (k : Nat) : Bool := (List.range 8).all fun j =>
  let t := 8*k+j
  if t < 165 then get t == pairMask t else true

set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem win0 : window 0 = true := by decide +kernel
private theorem win1 : window 1 = true := by decide +kernel
private theorem win2 : window 2 = true := by decide +kernel
private theorem win3 : window 3 = true := by decide +kernel
private theorem win4 : window 4 = true := by decide +kernel
private theorem win5 : window 5 = true := by decide +kernel
private theorem win6 : window 6 = true := by decide +kernel
private theorem win7 : window 7 = true := by decide +kernel
private theorem win8 : window 8 = true := by decide +kernel
private theorem win9 : window 9 = true := by decide +kernel
private theorem win10 : window 10 = true := by decide +kernel
private theorem win11 : window 11 = true := by decide +kernel
private theorem win12 : window 12 = true := by decide +kernel
private theorem win13 : window 13 = true := by decide +kernel
private theorem win14 : window 14 = true := by decide +kernel
private theorem win15 : window 15 = true := by decide +kernel
private theorem win16 : window 16 = true := by decide +kernel
private theorem win17 : window 17 = true := by decide +kernel
private theorem win18 : window 18 = true := by decide +kernel
private theorem win19 : window 19 = true := by decide +kernel
private theorem win20 : window 20 = true := by decide +kernel

private theorem windows (k : Nat) (hk : k < 21) : window k = true := by
  match k with
  | 0 => exact win0
  | 1 => exact win1
  | 2 => exact win2
  | 3 => exact win3
  | 4 => exact win4
  | 5 => exact win5
  | 6 => exact win6
  | 7 => exact win7
  | 8 => exact win8
  | 9 => exact win9
  | 10 => exact win10
  | 11 => exact win11
  | 12 => exact win12
  | 13 => exact win13
  | 14 => exact win14
  | 15 => exact win15
  | 16 => exact win16
  | 17 => exact win17
  | 18 => exact win18
  | 19 => exact win19
  | 20 => exact win20
  | _ + 21 => omega

theorem get_eq (t : Nat) (ht : t < 165) : get t = pairMask t := by
  have k : t/8 < 21 := by omega
  have i : t%8 < 8 := Nat.mod_lt _ (by decide)
  have matchIndex : 8*(t/8)+t%8=t := by omega
  have h := List.all_eq_true.mp (windows (t/8) k) (t%8) (List.mem_range.mpr i)
  simpa [matchIndex,ht] using h

/-- The argument captures the selected full or preferred orbit check. -/
def row (verify : Nat → Bool) (s : State) : Bool :=
  let used := occupied s
  (List.range 165).all fun t => (used &&& get t != 0) || verify t

theorem row_sound {verify : Nat → Bool} {s : State} (h : row verify s = true)
    {t : Nat} (ht : t < 165) (valid : allowed s t = true) : verify t = true := by
  have hz : occupied s &&& pairMask t = 0 := by
    simpa only [allowed, ht, decide_true, Bool.true_and, beq_iff_eq] using valid
  have ha := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa [get_eq t ht, hz] using ha

end E19Enum.MaskTable
