import Root917
namespace W40CheapBoards
def needsCheck (i : Nat) := !(selected.contains i) && W40Shortcut.index i == 0
private theorem addCount {s a b u v : Nat}
    (h : (List.range' s a).countP needsCheck = u)
    (k : (List.range' (s+a) b).countP needsCheck = v) :
    (List.range' s (a+b)).countP needsCheck = u+v := by
  rw [← List.range'_append_1,List.countP_append,h,k]
set_option maxRecDepth 16384 in
def cn0 : PLift ((List.range' 0 48).countP needsCheck = 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn1 : PLift ((List.range' 48 48).countP needsCheck = 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn2 : PLift ((List.range' 96 48).countP needsCheck = 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn3 : PLift ((List.range' 144 48).countP needsCheck = 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn4 : PLift ((List.range' 192 48).countP needsCheck = 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn5 : PLift ((List.range' 240 48).countP needsCheck = 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn6 : PLift ((List.range' 288 48).countP needsCheck = 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn7 : PLift ((List.range' 336 48).countP needsCheck = 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn8 : PLift ((List.range' 384 48).countP needsCheck = 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn9 : PLift ((List.range' 432 48).countP needsCheck = 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn10 : PLift ((List.range' 480 48).countP needsCheck = 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn11 : PLift ((List.range' 528 48).countP needsCheck = 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn12 : PLift ((List.range' 576 48).countP needsCheck = 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn13 : PLift ((List.range' 624 48).countP needsCheck = 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn14 : PLift ((List.range' 672 48).countP needsCheck = 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn15 : PLift ((List.range' 720 48).countP needsCheck = 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn16 : PLift ((List.range' 768 48).countP needsCheck = 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn17 : PLift ((List.range' 816 48).countP needsCheck = 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn18 : PLift ((List.range' 864 48).countP needsCheck = 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn19 : PLift ((List.range' 912 48).countP needsCheck = 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn20 : PLift ((List.range' 960 48).countP needsCheck = 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn21 : PLift ((List.range' 1008 48).countP needsCheck = 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn22 : PLift ((List.range' 1056 48).countP needsCheck = 37) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn23 : PLift ((List.range' 1104 48).countP needsCheck = 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn24 : PLift ((List.range' 1152 48).countP needsCheck = 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn25 : PLift ((List.range' 1200 48).countP needsCheck = 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn26 : PLift ((List.range' 1248 48).countP needsCheck = 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn27 : PLift ((List.range' 1296 48).countP needsCheck = 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn28 : PLift ((List.range' 1344 48).countP needsCheck = 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn29 : PLift ((List.range' 1392 48).countP needsCheck = 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn30 : PLift ((List.range' 1440 48).countP needsCheck = 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn31 : PLift ((List.range' 1488 48).countP needsCheck = 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn32 : PLift ((List.range' 1536 48).countP needsCheck = 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn33 : PLift ((List.range' 1584 48).countP needsCheck = 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn34 : PLift ((List.range' 1632 48).countP needsCheck = 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn35 : PLift ((List.range' 1680 48).countP needsCheck = 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn36 : PLift ((List.range' 1728 48).countP needsCheck = 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn37 : PLift ((List.range' 1776 48).countP needsCheck = 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn38 : PLift ((List.range' 1824 48).countP needsCheck = 34) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
def cn39 : PLift ((List.range' 1872 27).countP needsCheck = 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem residual_count : (List.range 1899).countP needsCheck = 917 := by
  rw [List.range_eq_range']
  exact (addCount (s:=0) (a:=960) (b:=939) (u:=438) (v:=479) (addCount (s:=0) (a:=480) (b:=480) (u:=205) (v:=233) (addCount (s:=0) (a:=240) (b:=240) (u:=98) (v:=107) (addCount (s:=0) (a:=96) (b:=144) (u:=34) (v:=64) (addCount (s:=0) (a:=48) (b:=48) (u:=13) (v:=21) cn0.down cn1.down) (addCount (s:=96) (a:=48) (b:=96) (u:=28) (v:=36) cn2.down (addCount (s:=144) (a:=48) (b:=48) (u:=15) (v:=21) cn3.down cn4.down))) (addCount (s:=240) (a:=96) (b:=144) (u:=25) (v:=82) (addCount (s:=240) (a:=48) (b:=48) (u:=2) (v:=23) cn5.down cn6.down) (addCount (s:=336) (a:=48) (b:=96) (u:=27) (v:=55) cn7.down (addCount (s:=384) (a:=48) (b:=48) (u:=28) (v:=27) cn8.down cn9.down)))) (addCount (s:=480) (a:=240) (b:=240) (u:=118) (v:=115) (addCount (s:=480) (a:=96) (b:=144) (u:=40) (v:=78) (addCount (s:=480) (a:=48) (b:=48) (u:=14) (v:=26) cn10.down cn11.down) (addCount (s:=576) (a:=48) (b:=96) (u:=21) (v:=57) cn12.down (addCount (s:=624) (a:=48) (b:=48) (u:=26) (v:=31) cn13.down cn14.down))) (addCount (s:=720) (a:=96) (b:=144) (u:=28) (v:=87) (addCount (s:=720) (a:=48) (b:=48) (u:=10) (v:=18) cn15.down cn16.down) (addCount (s:=816) (a:=48) (b:=96) (u:=27) (v:=60) cn17.down (addCount (s:=864) (a:=48) (b:=48) (u:=31) (v:=29) cn18.down cn19.down))))) (addCount (s:=960) (a:=480) (b:=459) (u:=221) (v:=258) (addCount (s:=960) (a:=240) (b:=240) (u:=127) (v:=94) (addCount (s:=960) (a:=96) (b:=144) (u:=39) (v:=88) (addCount (s:=960) (a:=48) (b:=48) (u:=21) (v:=18) cn20.down cn21.down) (addCount (s:=1056) (a:=48) (b:=96) (u:=37) (v:=51) cn22.down (addCount (s:=1104) (a:=48) (b:=48) (u:=25) (v:=26) cn23.down cn24.down))) (addCount (s:=1200) (a:=96) (b:=144) (u:=37) (v:=57) (addCount (s:=1200) (a:=48) (b:=48) (u:=25) (v:=12) cn25.down cn26.down) (addCount (s:=1296) (a:=48) (b:=96) (u:=23) (v:=34) cn27.down (addCount (s:=1344) (a:=48) (b:=48) (u:=19) (v:=15) cn28.down cn29.down)))) (addCount (s:=1440) (a:=240) (b:=219) (u:=127) (v:=131) (addCount (s:=1440) (a:=96) (b:=144) (u:=41) (v:=86) (addCount (s:=1440) (a:=48) (b:=48) (u:=22) (v:=19) cn30.down cn31.down) (addCount (s:=1536) (a:=48) (b:=96) (u:=29) (v:=57) cn32.down (addCount (s:=1584) (a:=48) (b:=48) (u:=28) (v:=29) cn33.down cn34.down))) (addCount (s:=1680) (a:=96) (b:=123) (u:=58) (v:=73) (addCount (s:=1680) (a:=48) (b:=48) (u:=27) (v:=31) cn35.down cn36.down) (addCount (s:=1776) (a:=48) (b:=75) (u:=24) (v:=49) cn37.down (addCount (s:=1824) (a:=48) (b:=27) (u:=34) (v:=15) cn38.down cn39.down))))))
#print axioms residual_count
end W40CheapBoards
