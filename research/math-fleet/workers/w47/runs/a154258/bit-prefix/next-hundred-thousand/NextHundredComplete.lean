import NextHundredB00
import NextHundredB01
import NextHundredB02
import NextHundredB03
import NextHundredB04
import NextHundredB05
import NextHundredB06
import NextHundredB07
import NextHundredB08
import NextHundredB09
import NextHundredB10
import NextHundredB11
import NextHundredB12
import NextHundredB13
import NextHundredB14
import NextHundredB15
import NextHundredB16
import NextHundredB17
import NextHundredB18
import NextHundredB19
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.NextHundredThousand
private theorem every (b : Fin 100) (i : Fin 1000) : Original (2000001+(1000*b.val+i.val)) := by
  fin_cases b
  · exact rows00 i
  · exact rows01 i
  · exact rows02 i
  · exact rows03 i
  · exact rows04 i
  · exact rows05 i
  · exact rows06 i
  · exact rows07 i
  · exact rows08 i
  · exact rows09 i
  · exact rows10 i
  · exact rows11 i
  · exact rows12 i
  · exact rows13 i
  · exact rows14 i
  · exact rows15 i
  · exact rows16 i
  · exact rows17 i
  · exact rows18 i
  · exact rows19 i
  · exact rows20 i
  · exact rows21 i
  · exact rows22 i
  · exact rows23 i
  · exact rows24 i
  · exact rows25 i
  · exact rows26 i
  · exact rows27 i
  · exact rows28 i
  · exact rows29 i
  · exact rows30 i
  · exact rows31 i
  · exact rows32 i
  · exact rows33 i
  · exact rows34 i
  · exact rows35 i
  · exact rows36 i
  · exact rows37 i
  · exact rows38 i
  · exact rows39 i
  · exact rows40 i
  · exact rows41 i
  · exact rows42 i
  · exact rows43 i
  · exact rows44 i
  · exact rows45 i
  · exact rows46 i
  · exact rows47 i
  · exact rows48 i
  · exact rows49 i
  · exact rows50 i
  · exact rows51 i
  · exact rows52 i
  · exact rows53 i
  · exact rows54 i
  · exact rows55 i
  · exact rows56 i
  · exact rows57 i
  · exact rows58 i
  · exact rows59 i
  · exact rows60 i
  · exact rows61 i
  · exact rows62 i
  · exact rows63 i
  · exact rows64 i
  · exact rows65 i
  · exact rows66 i
  · exact rows67 i
  · exact rows68 i
  · exact rows69 i
  · exact rows70 i
  · exact rows71 i
  · exact rows72 i
  · exact rows73 i
  · exact rows74 i
  · exact rows75 i
  · exact rows76 i
  · exact rows77 i
  · exact rows78 i
  · exact rows79 i
  · exact rows80 i
  · exact rows81 i
  · exact rows82 i
  · exact rows83 i
  · exact rows84 i
  · exact rows85 i
  · exact rows86 i
  · exact rows87 i
  · exact rows88 i
  · exact rows89 i
  · exact rows90 i
  · exact rows91 i
  · exact rows92 i
  · exact rows93 i
  · exact rows94 i
  · exact rows95 i
  · exact rows96 i
  · exact rows97 i
  · exact rows98 i
  · exact rows99 i

theorem exact_next_hundred_thousand (n : ℕ) (lo : 2000001≤n) (hi : n≤2100000) : Original n := by
  let k := n-2000001
  have cap : k<100000 := by dsimp [k]; omega
  have h := every ⟨k/1000,by omega⟩ ⟨k%1000,by omega⟩
  change Original (2000001+(1000*(k/1000)+k%1000)) at h
  rw [show 2000001+(1000*(k/1000)+k%1000)=n by dsimp [k]; omega] at h
  exact h

#print axioms exact_next_hundred_thousand
end A154258.NextHundredThousand
