import Shell16Row000
import Shell16Row001
import Shell16Row002
import Shell16Row003
import Shell16Row004
import Shell16Row005
import Shell16Row006
import Shell16Row007
import Shell16Row008
import Shell16Row009
import Shell16Row010
import Shell16Row011
import Shell16Row012
import Shell16Row013
import Shell16Row014
import Shell16Row015
import Shell16Row016
import Shell16Row017
import Shell16Row018
import Shell16Row019
import Shell16Row020
import Shell16Row021
import Shell16Row022
import Shell16Row023
import Shell16Row024
import Shell16Row025
import Shell16Row026
import Shell16Row027
import Shell16Row028
import Shell16Row029
import Shell16Row030
import Shell16Row031
import Shell16Row032
import Shell16Row033
import Shell16Row034
import Shell16Row035
import Shell16Row036
import Shell16Row037
import Shell16Row038
import Shell16Row039
import Shell16Row040
import Shell16Row041
import Shell16Row042
import Shell16Row043
import Shell16Row044
import Shell16Row045
import Shell16Row046
import Shell16Row047
import Shell16Row048
import Shell16Row049
import Shell16Row050
import Shell16Row051
import Shell16Row052
import Shell16Row053
import Shell16Row054
import Shell16Row055
import Shell16Row056
import Shell16Row057
import Shell16Row058
import Shell16Row059
import Shell16Row060
import Shell16Row061
import Shell16Row062
import Shell16Row063
import Shell16Row064
import Shell16Row065
import Shell16Row066
import Shell16Row067
import Shell16Row068
import Shell16Row069
import Shell16Row070
import Shell16Row071
import Shell16Row072
import Shell16Row073
import Shell16Row074
import Shell16Row075
import Shell16Row076
import Shell16Row077
import Shell16Row078
import Shell16Row079
import Shell16Row080
import Shell16Row081
import Shell16Row082
import Shell16Row083
import Shell16Row084
import Shell16Row085
import Shell16Row086
import Shell16Row087
import Shell16Row088
import Shell16Row089
import Shell16Row090
import Shell16Row091
import Shell16Row092
import Shell16Row093
import Shell16Row094
import Shell16Row095
import Shell16Row096
import Shell16Row097
import Shell16Row098
import Shell16Row099
import Shell16Row100
import Shell16Row101
import Shell16Row102
import Shell16Row103
import Shell16Row104
import Shell16Row105
import Shell16Row106
import Shell16Row107
import Shell16Row108
import Shell16Row109
import Shell16Row110
import Shell16Row111
import Shell16Row112
import Shell16Row113
import Shell16Row114
import Shell16Row115
import Shell16Row116
import Shell16Row117
import Shell16Row118
import Shell16Row119
import Shell16Row120
import Shell16Row121
import Shell16Row122
import Shell16Row123
import Shell16Row124
import Shell16Row125
import Shell16Row126
import Shell16Row127
import Shell16Row128
import Shell16Row129
import Shell16Row130
import Shell16Row131
import Shell16Row132
import Shell16Row133
import Shell16Row134
import Shell16Row135
import Shell16Row136
import Shell16Row137
import Shell16Row138
import Shell16Row139
import Shell16Row140
import Shell16Row141
import Shell16Row142
import Shell16Row143
import Shell16Row144
import Shell16Row145
import Shell16Row146
import Shell16Row147
import Shell16Row148
import Shell16Row149
import Shell16Row150
import Shell16Row151
import Shell16Row152
import Shell16Row153
import Shell16Row154
import Shell16Row155
import Shell16Row156
import Shell16Row157
import Shell16Row158
import Shell16Row159
import Shell16Row160
import Shell16Row161
import Shell16Row162
import Shell16Row163
import Shell16Row164
import Shell16Row165
import Shell16Row166
import Shell16Row167
import Shell16Row168
import Shell16Row169
import Shell16Row170
import Shell16Row171
import Shell16Row172
import Shell16Row173
import Shell16Row174
import Shell16Row175
import Shell16Row176
import Shell16Row177
import Shell16Row178
import Shell16Row179
import Shell16Row180
import Shell16Row181
import Shell16Row182
import Shell16Row183
import Shell16Row184
import Shell16Row185
import Shell16Row186
import Shell16Row187
import Shell16Row188
import Shell16Row189
import Shell16Row190
import Shell16Row191
import Shell16Row192
import Shell16Row193
import Shell16Row194

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace A154258.Shell16Table

open A154258.FiniteShell
theorem cover : ∀ i : Fin 195, ∀ j : Fin 98, ∃ w : Witness, RowCheck root 375 f p i.val j.val w := by
  intro i
  fin_cases i
  · intro j
    exact ⟨Shell16Row000.atIndex j.val,Shell16Row000.checked j⟩
  · intro j
    exact ⟨Shell16Row001.atIndex j.val,Shell16Row001.checked j⟩
  · intro j
    exact ⟨Shell16Row002.atIndex j.val,Shell16Row002.checked j⟩
  · intro j
    exact ⟨Shell16Row003.atIndex j.val,Shell16Row003.checked j⟩
  · intro j
    exact ⟨Shell16Row004.atIndex j.val,Shell16Row004.checked j⟩
  · intro j
    exact ⟨Shell16Row005.atIndex j.val,Shell16Row005.checked j⟩
  · intro j
    exact ⟨Shell16Row006.atIndex j.val,Shell16Row006.checked j⟩
  · intro j
    exact ⟨Shell16Row007.atIndex j.val,Shell16Row007.checked j⟩
  · intro j
    exact ⟨Shell16Row008.atIndex j.val,Shell16Row008.checked j⟩
  · intro j
    exact ⟨Shell16Row009.atIndex j.val,Shell16Row009.checked j⟩
  · intro j
    exact ⟨Shell16Row010.atIndex j.val,Shell16Row010.checked j⟩
  · intro j
    exact ⟨Shell16Row011.atIndex j.val,Shell16Row011.checked j⟩
  · intro j
    exact ⟨Shell16Row012.atIndex j.val,Shell16Row012.checked j⟩
  · intro j
    exact ⟨Shell16Row013.atIndex j.val,Shell16Row013.checked j⟩
  · intro j
    exact ⟨Shell16Row014.atIndex j.val,Shell16Row014.checked j⟩
  · intro j
    exact ⟨Shell16Row015.atIndex j.val,Shell16Row015.checked j⟩
  · intro j
    exact ⟨Shell16Row016.atIndex j.val,Shell16Row016.checked j⟩
  · intro j
    exact ⟨Shell16Row017.atIndex j.val,Shell16Row017.checked j⟩
  · intro j
    exact ⟨Shell16Row018.atIndex j.val,Shell16Row018.checked j⟩
  · intro j
    exact ⟨Shell16Row019.atIndex j.val,Shell16Row019.checked j⟩
  · intro j
    exact ⟨Shell16Row020.atIndex j.val,Shell16Row020.checked j⟩
  · intro j
    exact ⟨Shell16Row021.atIndex j.val,Shell16Row021.checked j⟩
  · intro j
    exact ⟨Shell16Row022.atIndex j.val,Shell16Row022.checked j⟩
  · intro j
    exact ⟨Shell16Row023.atIndex j.val,Shell16Row023.checked j⟩
  · intro j
    exact ⟨Shell16Row024.atIndex j.val,Shell16Row024.checked j⟩
  · intro j
    exact ⟨Shell16Row025.atIndex j.val,Shell16Row025.checked j⟩
  · intro j
    exact ⟨Shell16Row026.atIndex j.val,Shell16Row026.checked j⟩
  · intro j
    exact ⟨Shell16Row027.atIndex j.val,Shell16Row027.checked j⟩
  · intro j
    exact ⟨Shell16Row028.atIndex j.val,Shell16Row028.checked j⟩
  · intro j
    exact ⟨Shell16Row029.atIndex j.val,Shell16Row029.checked j⟩
  · intro j
    exact ⟨Shell16Row030.atIndex j.val,Shell16Row030.checked j⟩
  · intro j
    exact ⟨Shell16Row031.atIndex j.val,Shell16Row031.checked j⟩
  · intro j
    exact ⟨Shell16Row032.atIndex j.val,Shell16Row032.checked j⟩
  · intro j
    exact ⟨Shell16Row033.atIndex j.val,Shell16Row033.checked j⟩
  · intro j
    exact ⟨Shell16Row034.atIndex j.val,Shell16Row034.checked j⟩
  · intro j
    exact ⟨Shell16Row035.atIndex j.val,Shell16Row035.checked j⟩
  · intro j
    exact ⟨Shell16Row036.atIndex j.val,Shell16Row036.checked j⟩
  · intro j
    exact ⟨Shell16Row037.atIndex j.val,Shell16Row037.checked j⟩
  · intro j
    exact ⟨Shell16Row038.atIndex j.val,Shell16Row038.checked j⟩
  · intro j
    exact ⟨Shell16Row039.atIndex j.val,Shell16Row039.checked j⟩
  · intro j
    exact ⟨Shell16Row040.atIndex j.val,Shell16Row040.checked j⟩
  · intro j
    exact ⟨Shell16Row041.atIndex j.val,Shell16Row041.checked j⟩
  · intro j
    exact ⟨Shell16Row042.atIndex j.val,Shell16Row042.checked j⟩
  · intro j
    exact ⟨Shell16Row043.atIndex j.val,Shell16Row043.checked j⟩
  · intro j
    exact ⟨Shell16Row044.atIndex j.val,Shell16Row044.checked j⟩
  · intro j
    exact ⟨Shell16Row045.atIndex j.val,Shell16Row045.checked j⟩
  · intro j
    exact ⟨Shell16Row046.atIndex j.val,Shell16Row046.checked j⟩
  · intro j
    exact ⟨Shell16Row047.atIndex j.val,Shell16Row047.checked j⟩
  · intro j
    exact ⟨Shell16Row048.atIndex j.val,Shell16Row048.checked j⟩
  · intro j
    exact ⟨Shell16Row049.atIndex j.val,Shell16Row049.checked j⟩
  · intro j
    exact ⟨Shell16Row050.atIndex j.val,Shell16Row050.checked j⟩
  · intro j
    exact ⟨Shell16Row051.atIndex j.val,Shell16Row051.checked j⟩
  · intro j
    exact ⟨Shell16Row052.atIndex j.val,Shell16Row052.checked j⟩
  · intro j
    exact ⟨Shell16Row053.atIndex j.val,Shell16Row053.checked j⟩
  · intro j
    exact ⟨Shell16Row054.atIndex j.val,Shell16Row054.checked j⟩
  · intro j
    exact ⟨Shell16Row055.atIndex j.val,Shell16Row055.checked j⟩
  · intro j
    exact ⟨Shell16Row056.atIndex j.val,Shell16Row056.checked j⟩
  · intro j
    exact ⟨Shell16Row057.atIndex j.val,Shell16Row057.checked j⟩
  · intro j
    exact ⟨Shell16Row058.atIndex j.val,Shell16Row058.checked j⟩
  · intro j
    exact ⟨Shell16Row059.atIndex j.val,Shell16Row059.checked j⟩
  · intro j
    exact ⟨Shell16Row060.atIndex j.val,Shell16Row060.checked j⟩
  · intro j
    exact ⟨Shell16Row061.atIndex j.val,Shell16Row061.checked j⟩
  · intro j
    exact ⟨Shell16Row062.atIndex j.val,Shell16Row062.checked j⟩
  · intro j
    exact ⟨Shell16Row063.atIndex j.val,Shell16Row063.checked j⟩
  · intro j
    exact ⟨Shell16Row064.atIndex j.val,Shell16Row064.checked j⟩
  · intro j
    exact ⟨Shell16Row065.atIndex j.val,Shell16Row065.checked j⟩
  · intro j
    exact ⟨Shell16Row066.atIndex j.val,Shell16Row066.checked j⟩
  · intro j
    exact ⟨Shell16Row067.atIndex j.val,Shell16Row067.checked j⟩
  · intro j
    exact ⟨Shell16Row068.atIndex j.val,Shell16Row068.checked j⟩
  · intro j
    exact ⟨Shell16Row069.atIndex j.val,Shell16Row069.checked j⟩
  · intro j
    exact ⟨Shell16Row070.atIndex j.val,Shell16Row070.checked j⟩
  · intro j
    exact ⟨Shell16Row071.atIndex j.val,Shell16Row071.checked j⟩
  · intro j
    exact ⟨Shell16Row072.atIndex j.val,Shell16Row072.checked j⟩
  · intro j
    exact ⟨Shell16Row073.atIndex j.val,Shell16Row073.checked j⟩
  · intro j
    exact ⟨Shell16Row074.atIndex j.val,Shell16Row074.checked j⟩
  · intro j
    exact ⟨Shell16Row075.atIndex j.val,Shell16Row075.checked j⟩
  · intro j
    exact ⟨Shell16Row076.atIndex j.val,Shell16Row076.checked j⟩
  · intro j
    exact ⟨Shell16Row077.atIndex j.val,Shell16Row077.checked j⟩
  · intro j
    exact ⟨Shell16Row078.atIndex j.val,Shell16Row078.checked j⟩
  · intro j
    exact ⟨Shell16Row079.atIndex j.val,Shell16Row079.checked j⟩
  · intro j
    exact ⟨Shell16Row080.atIndex j.val,Shell16Row080.checked j⟩
  · intro j
    exact ⟨Shell16Row081.atIndex j.val,Shell16Row081.checked j⟩
  · intro j
    exact ⟨Shell16Row082.atIndex j.val,Shell16Row082.checked j⟩
  · intro j
    exact ⟨Shell16Row083.atIndex j.val,Shell16Row083.checked j⟩
  · intro j
    exact ⟨Shell16Row084.atIndex j.val,Shell16Row084.checked j⟩
  · intro j
    exact ⟨Shell16Row085.atIndex j.val,Shell16Row085.checked j⟩
  · intro j
    exact ⟨Shell16Row086.atIndex j.val,Shell16Row086.checked j⟩
  · intro j
    exact ⟨Shell16Row087.atIndex j.val,Shell16Row087.checked j⟩
  · intro j
    exact ⟨Shell16Row088.atIndex j.val,Shell16Row088.checked j⟩
  · intro j
    exact ⟨Shell16Row089.atIndex j.val,Shell16Row089.checked j⟩
  · intro j
    exact ⟨Shell16Row090.atIndex j.val,Shell16Row090.checked j⟩
  · intro j
    exact ⟨Shell16Row091.atIndex j.val,Shell16Row091.checked j⟩
  · intro j
    exact ⟨Shell16Row092.atIndex j.val,Shell16Row092.checked j⟩
  · intro j
    exact ⟨Shell16Row093.atIndex j.val,Shell16Row093.checked j⟩
  · intro j
    exact ⟨Shell16Row094.atIndex j.val,Shell16Row094.checked j⟩
  · intro j
    exact ⟨Shell16Row095.atIndex j.val,Shell16Row095.checked j⟩
  · intro j
    exact ⟨Shell16Row096.atIndex j.val,Shell16Row096.checked j⟩
  · intro j
    exact ⟨Shell16Row097.atIndex j.val,Shell16Row097.checked j⟩
  · intro j
    exact ⟨Shell16Row098.atIndex j.val,Shell16Row098.checked j⟩
  · intro j
    exact ⟨Shell16Row099.atIndex j.val,Shell16Row099.checked j⟩
  · intro j
    exact ⟨Shell16Row100.atIndex j.val,Shell16Row100.checked j⟩
  · intro j
    exact ⟨Shell16Row101.atIndex j.val,Shell16Row101.checked j⟩
  · intro j
    exact ⟨Shell16Row102.atIndex j.val,Shell16Row102.checked j⟩
  · intro j
    exact ⟨Shell16Row103.atIndex j.val,Shell16Row103.checked j⟩
  · intro j
    exact ⟨Shell16Row104.atIndex j.val,Shell16Row104.checked j⟩
  · intro j
    exact ⟨Shell16Row105.atIndex j.val,Shell16Row105.checked j⟩
  · intro j
    exact ⟨Shell16Row106.atIndex j.val,Shell16Row106.checked j⟩
  · intro j
    exact ⟨Shell16Row107.atIndex j.val,Shell16Row107.checked j⟩
  · intro j
    exact ⟨Shell16Row108.atIndex j.val,Shell16Row108.checked j⟩
  · intro j
    exact ⟨Shell16Row109.atIndex j.val,Shell16Row109.checked j⟩
  · intro j
    exact ⟨Shell16Row110.atIndex j.val,Shell16Row110.checked j⟩
  · intro j
    exact ⟨Shell16Row111.atIndex j.val,Shell16Row111.checked j⟩
  · intro j
    exact ⟨Shell16Row112.atIndex j.val,Shell16Row112.checked j⟩
  · intro j
    exact ⟨Shell16Row113.atIndex j.val,Shell16Row113.checked j⟩
  · intro j
    exact ⟨Shell16Row114.atIndex j.val,Shell16Row114.checked j⟩
  · intro j
    exact ⟨Shell16Row115.atIndex j.val,Shell16Row115.checked j⟩
  · intro j
    exact ⟨Shell16Row116.atIndex j.val,Shell16Row116.checked j⟩
  · intro j
    exact ⟨Shell16Row117.atIndex j.val,Shell16Row117.checked j⟩
  · intro j
    exact ⟨Shell16Row118.atIndex j.val,Shell16Row118.checked j⟩
  · intro j
    exact ⟨Shell16Row119.atIndex j.val,Shell16Row119.checked j⟩
  · intro j
    exact ⟨Shell16Row120.atIndex j.val,Shell16Row120.checked j⟩
  · intro j
    exact ⟨Shell16Row121.atIndex j.val,Shell16Row121.checked j⟩
  · intro j
    exact ⟨Shell16Row122.atIndex j.val,Shell16Row122.checked j⟩
  · intro j
    exact ⟨Shell16Row123.atIndex j.val,Shell16Row123.checked j⟩
  · intro j
    exact ⟨Shell16Row124.atIndex j.val,Shell16Row124.checked j⟩
  · intro j
    exact ⟨Shell16Row125.atIndex j.val,Shell16Row125.checked j⟩
  · intro j
    exact ⟨Shell16Row126.atIndex j.val,Shell16Row126.checked j⟩
  · intro j
    exact ⟨Shell16Row127.atIndex j.val,Shell16Row127.checked j⟩
  · intro j
    exact ⟨Shell16Row128.atIndex j.val,Shell16Row128.checked j⟩
  · intro j
    exact ⟨Shell16Row129.atIndex j.val,Shell16Row129.checked j⟩
  · intro j
    exact ⟨Shell16Row130.atIndex j.val,Shell16Row130.checked j⟩
  · intro j
    exact ⟨Shell16Row131.atIndex j.val,Shell16Row131.checked j⟩
  · intro j
    exact ⟨Shell16Row132.atIndex j.val,Shell16Row132.checked j⟩
  · intro j
    exact ⟨Shell16Row133.atIndex j.val,Shell16Row133.checked j⟩
  · intro j
    exact ⟨Shell16Row134.atIndex j.val,Shell16Row134.checked j⟩
  · intro j
    exact ⟨Shell16Row135.atIndex j.val,Shell16Row135.checked j⟩
  · intro j
    exact ⟨Shell16Row136.atIndex j.val,Shell16Row136.checked j⟩
  · intro j
    exact ⟨Shell16Row137.atIndex j.val,Shell16Row137.checked j⟩
  · intro j
    exact ⟨Shell16Row138.atIndex j.val,Shell16Row138.checked j⟩
  · intro j
    exact ⟨Shell16Row139.atIndex j.val,Shell16Row139.checked j⟩
  · intro j
    exact ⟨Shell16Row140.atIndex j.val,Shell16Row140.checked j⟩
  · intro j
    exact ⟨Shell16Row141.atIndex j.val,Shell16Row141.checked j⟩
  · intro j
    exact ⟨Shell16Row142.atIndex j.val,Shell16Row142.checked j⟩
  · intro j
    exact ⟨Shell16Row143.atIndex j.val,Shell16Row143.checked j⟩
  · intro j
    exact ⟨Shell16Row144.atIndex j.val,Shell16Row144.checked j⟩
  · intro j
    exact ⟨Shell16Row145.atIndex j.val,Shell16Row145.checked j⟩
  · intro j
    exact ⟨Shell16Row146.atIndex j.val,Shell16Row146.checked j⟩
  · intro j
    exact ⟨Shell16Row147.atIndex j.val,Shell16Row147.checked j⟩
  · intro j
    exact ⟨Shell16Row148.atIndex j.val,Shell16Row148.checked j⟩
  · intro j
    exact ⟨Shell16Row149.atIndex j.val,Shell16Row149.checked j⟩
  · intro j
    exact ⟨Shell16Row150.atIndex j.val,Shell16Row150.checked j⟩
  · intro j
    exact ⟨Shell16Row151.atIndex j.val,Shell16Row151.checked j⟩
  · intro j
    exact ⟨Shell16Row152.atIndex j.val,Shell16Row152.checked j⟩
  · intro j
    exact ⟨Shell16Row153.atIndex j.val,Shell16Row153.checked j⟩
  · intro j
    exact ⟨Shell16Row154.atIndex j.val,Shell16Row154.checked j⟩
  · intro j
    exact ⟨Shell16Row155.atIndex j.val,Shell16Row155.checked j⟩
  · intro j
    exact ⟨Shell16Row156.atIndex j.val,Shell16Row156.checked j⟩
  · intro j
    exact ⟨Shell16Row157.atIndex j.val,Shell16Row157.checked j⟩
  · intro j
    exact ⟨Shell16Row158.atIndex j.val,Shell16Row158.checked j⟩
  · intro j
    exact ⟨Shell16Row159.atIndex j.val,Shell16Row159.checked j⟩
  · intro j
    exact ⟨Shell16Row160.atIndex j.val,Shell16Row160.checked j⟩
  · intro j
    exact ⟨Shell16Row161.atIndex j.val,Shell16Row161.checked j⟩
  · intro j
    exact ⟨Shell16Row162.atIndex j.val,Shell16Row162.checked j⟩
  · intro j
    exact ⟨Shell16Row163.atIndex j.val,Shell16Row163.checked j⟩
  · intro j
    exact ⟨Shell16Row164.atIndex j.val,Shell16Row164.checked j⟩
  · intro j
    exact ⟨Shell16Row165.atIndex j.val,Shell16Row165.checked j⟩
  · intro j
    exact ⟨Shell16Row166.atIndex j.val,Shell16Row166.checked j⟩
  · intro j
    exact ⟨Shell16Row167.atIndex j.val,Shell16Row167.checked j⟩
  · intro j
    exact ⟨Shell16Row168.atIndex j.val,Shell16Row168.checked j⟩
  · intro j
    exact ⟨Shell16Row169.atIndex j.val,Shell16Row169.checked j⟩
  · intro j
    exact ⟨Shell16Row170.atIndex j.val,Shell16Row170.checked j⟩
  · intro j
    exact ⟨Shell16Row171.atIndex j.val,Shell16Row171.checked j⟩
  · intro j
    exact ⟨Shell16Row172.atIndex j.val,Shell16Row172.checked j⟩
  · intro j
    exact ⟨Shell16Row173.atIndex j.val,Shell16Row173.checked j⟩
  · intro j
    exact ⟨Shell16Row174.atIndex j.val,Shell16Row174.checked j⟩
  · intro j
    exact ⟨Shell16Row175.atIndex j.val,Shell16Row175.checked j⟩
  · intro j
    exact ⟨Shell16Row176.atIndex j.val,Shell16Row176.checked j⟩
  · intro j
    exact ⟨Shell16Row177.atIndex j.val,Shell16Row177.checked j⟩
  · intro j
    exact ⟨Shell16Row178.atIndex j.val,Shell16Row178.checked j⟩
  · intro j
    exact ⟨Shell16Row179.atIndex j.val,Shell16Row179.checked j⟩
  · intro j
    exact ⟨Shell16Row180.atIndex j.val,Shell16Row180.checked j⟩
  · intro j
    exact ⟨Shell16Row181.atIndex j.val,Shell16Row181.checked j⟩
  · intro j
    exact ⟨Shell16Row182.atIndex j.val,Shell16Row182.checked j⟩
  · intro j
    exact ⟨Shell16Row183.atIndex j.val,Shell16Row183.checked j⟩
  · intro j
    exact ⟨Shell16Row184.atIndex j.val,Shell16Row184.checked j⟩
  · intro j
    exact ⟨Shell16Row185.atIndex j.val,Shell16Row185.checked j⟩
  · intro j
    exact ⟨Shell16Row186.atIndex j.val,Shell16Row186.checked j⟩
  · intro j
    exact ⟨Shell16Row187.atIndex j.val,Shell16Row187.checked j⟩
  · intro j
    exact ⟨Shell16Row188.atIndex j.val,Shell16Row188.checked j⟩
  · intro j
    exact ⟨Shell16Row189.atIndex j.val,Shell16Row189.checked j⟩
  · intro j
    exact ⟨Shell16Row190.atIndex j.val,Shell16Row190.checked j⟩
  · intro j
    exact ⟨Shell16Row191.atIndex j.val,Shell16Row191.checked j⟩
  · intro j
    exact ⟨Shell16Row192.atIndex j.val,Shell16Row192.checked j⟩
  · intro j
    exact ⟨Shell16Row193.atIndex j.val,Shell16Row193.checked j⟩
  · intro j
    exact ⟨Shell16Row194.atIndex j.val,Shell16Row194.checked j⟩

theorem all_inputs_of_primes (primes : ∀ k, (p k).Prime) (n i j : ℕ)
    (cap : n < (root+1)^2) (hi : 1 < i) (hj : 1 < j)
    (eligible : Odd (Nat.fib i) ∨ Odd (Nat.fib j))
    (sum : root^2+Nat.fib i+(Nat.fib j)^2=n) : Survives root n :=
  complete_shell (I:=195) (J:=98) (U:=375) (f:=f) (p:=p) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) correct_fibonacci primes cover n i j cap hi hj eligible sum

end A154258.Shell16Table
