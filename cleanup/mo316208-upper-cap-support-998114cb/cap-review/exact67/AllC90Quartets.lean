import Sum001
import Sum003
import Sum005
import Sum007
import Sum009
import Sum011
import Sum013
import Sum015
import Sum017
import Sum019
import Sum021
import Sum023
import Sum025
import Sum027
import Sum029
import Sum031
import Sum033
import Sum035
import Sum037
import Sum039
import Sum041
import Sum043
import Sum045
import Sum047
import Sum049
import Sum051
import Sum053
import Sum055
import Sum057
import Sum059
import Sum061
import Sum063
import Sum065
import Sum067
import Sum069
import Sum071
import Sum073
import Sum075
import Sum077
import Sum079
import Sum081
import Sum083
import Sum085
import Sum087
import Sum089
import Sum091
import Sum093
import Sum095
import Sum097
import Sum099
import Sum101
import Sum103
import Sum105
import Sum107
import Sum109
import Sum111
import Sum113
import Sum115
import Sum117
import Sum119
import Sum121
import Sum123
import Sum125
import Sum127
import Sum129
import Sum131
import Sum133
import Sum135
import Sum137
import Sum139
import Sum141
import Sum143
import Sum145
import Sum147
import Sum149
import Sum151
import Sum153
import Sum155
import Sum157
import Sum159
import Sum161
import Sum163
import Sum165
import Sum167
import Sum169
import Sum171
import Sum173
import Sum175
import Sum177
import Sum179
import Sum181
import Sum183
import Sum185
import Sum187
import Sum189
import Sum191
import Sum193
import Sum195
import Sum197
import Sum199

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noEligibleDegreeCover {S a b c d : Int} (h : Eligible S a b c d) (chosen : Tile → Prop) :
    ¬ DegreeCover (crossing S a b c d) chosen := by
  obtain ⟨hs, hq⟩ := quartet_complete h
  rw [show oddSums = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153, 155, 157, 159, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193, 195, 197, 199] by decide] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noneAt001 _ hq chosen
  · exact noneAt003 _ hq chosen
  · exact noneAt005 _ hq chosen
  · exact noneAt007 _ hq chosen
  · exact noneAt009 _ hq chosen
  · exact noneAt011 _ hq chosen
  · exact noneAt013 _ hq chosen
  · exact noneAt015 _ hq chosen
  · exact noneAt017 _ hq chosen
  · exact noneAt019 _ hq chosen
  · exact noneAt021 _ hq chosen
  · exact noneAt023 _ hq chosen
  · exact noneAt025 _ hq chosen
  · exact noneAt027 _ hq chosen
  · exact noneAt029 _ hq chosen
  · exact noneAt031 _ hq chosen
  · exact noneAt033 _ hq chosen
  · exact noneAt035 _ hq chosen
  · exact noneAt037 _ hq chosen
  · exact noneAt039 _ hq chosen
  · exact noneAt041 _ hq chosen
  · exact noneAt043 _ hq chosen
  · exact noneAt045 _ hq chosen
  · exact noneAt047 _ hq chosen
  · exact noneAt049 _ hq chosen
  · exact noneAt051 _ hq chosen
  · exact noneAt053 _ hq chosen
  · exact noneAt055 _ hq chosen
  · exact noneAt057 _ hq chosen
  · exact noneAt059 _ hq chosen
  · exact noneAt061 _ hq chosen
  · exact noneAt063 _ hq chosen
  · exact noneAt065 _ hq chosen
  · exact noneAt067 _ hq chosen
  · exact noneAt069 _ hq chosen
  · exact noneAt071 _ hq chosen
  · exact noneAt073 _ hq chosen
  · exact noneAt075 _ hq chosen
  · exact noneAt077 _ hq chosen
  · exact noneAt079 _ hq chosen
  · exact noneAt081 _ hq chosen
  · exact noneAt083 _ hq chosen
  · exact noneAt085 _ hq chosen
  · exact noneAt087 _ hq chosen
  · exact noneAt089 _ hq chosen
  · exact noneAt091 _ hq chosen
  · exact noneAt093 _ hq chosen
  · exact noneAt095 _ hq chosen
  · exact noneAt097 _ hq chosen
  · exact noneAt099 _ hq chosen
  · exact noneAt101 _ hq chosen
  · exact noneAt103 _ hq chosen
  · exact noneAt105 _ hq chosen
  · exact noneAt107 _ hq chosen
  · exact noneAt109 _ hq chosen
  · exact noneAt111 _ hq chosen
  · exact noneAt113 _ hq chosen
  · exact noneAt115 _ hq chosen
  · exact noneAt117 _ hq chosen
  · exact noneAt119 _ hq chosen
  · exact noneAt121 _ hq chosen
  · exact noneAt123 _ hq chosen
  · exact noneAt125 _ hq chosen
  · exact noneAt127 _ hq chosen
  · exact noneAt129 _ hq chosen
  · exact noneAt131 _ hq chosen
  · exact noneAt133 _ hq chosen
  · exact noneAt135 _ hq chosen
  · exact noneAt137 _ hq chosen
  · exact noneAt139 _ hq chosen
  · exact noneAt141 _ hq chosen
  · exact noneAt143 _ hq chosen
  · exact noneAt145 _ hq chosen
  · exact noneAt147 _ hq chosen
  · exact noneAt149 _ hq chosen
  · exact noneAt151 _ hq chosen
  · exact noneAt153 _ hq chosen
  · exact noneAt155 _ hq chosen
  · exact noneAt157 _ hq chosen
  · exact noneAt159 _ hq chosen
  · exact noneAt161 _ hq chosen
  · exact noneAt163 _ hq chosen
  · exact noneAt165 _ hq chosen
  · exact noneAt167 _ hq chosen
  · exact noneAt169 _ hq chosen
  · exact noneAt171 _ hq chosen
  · exact noneAt173 _ hq chosen
  · exact noneAt175 _ hq chosen
  · exact noneAt177 _ hq chosen
  · exact noneAt179 _ hq chosen
  · exact noneAt181 _ hq chosen
  · exact noneAt183 _ hq chosen
  · exact noneAt185 _ hq chosen
  · exact noneAt187 _ hq chosen
  · exact noneAt189 _ hq chosen
  · exact noneAt191 _ hq chosen
  · exact noneAt193 _ hq chosen
  · exact noneAt195 _ hq chosen
  · exact noneAt197 _ hq chosen
  · exact noneAt199 _ hq chosen
end ExactTileC90All
