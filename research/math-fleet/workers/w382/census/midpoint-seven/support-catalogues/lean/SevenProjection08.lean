import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers3131 (parent : Alternatives 3130 21 words3130) :
    Alternatives 3131 21 [] := by
  have table : words3130.filter (fun w => compatible w 3131) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3163 (parent : Alternatives 3155 21 words3155) :
    Alternatives 3163 21 [] := by
  have table : words3155.filter (fun w => compatible w 3163) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3175 (parent : Alternatives 3174 21 words3174) :
    Alternatives 3175 21 [] := by
  have table : words3174.filter (fun w => compatible w 3175) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3179 (parent : Alternatives 3178 21 words3178) :
    Alternatives 3179 21 [] := by
  have table : words3178.filter (fun w => compatible w 3179) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3181 (parent : Alternatives 1133 21 words1133) :
    Alternatives 3181 21 [] := by
  have table : words1133.filter (fun w => compatible w 3181) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3182 (parent : Alternatives 3178 21 words3178) :
    Alternatives 3182 21 [] := by
  have table : words3178.filter (fun w => compatible w 3182) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3187 (parent : Alternatives 3155 21 words3155) :
    Alternatives 3187 21 [] := by
  have table : words3155.filter (fun w => compatible w 3187) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3190 (parent : Alternatives 3174 21 words3174) :
    Alternatives 3190 21 [] := by
  have table : words3174.filter (fun w => compatible w 3190) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3229 (parent : Alternatives 1181 21 words1181) :
    Alternatives 3229 21 [] := by
  have table : words1181.filter (fun w => compatible w 3229) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3239 (parent : Alternatives 1191 21 words1191) :
    Alternatives 3239 21 [] := by
  have table : words1191.filter (fun w => compatible w 3239) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3245 (parent : Alternatives 3241 21 words3241) :
    Alternatives 3245 21 [] := by
  have table : words3241.filter (fun w => compatible w 3245) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3253 (parent : Alternatives 1205 21 words1205) :
    Alternatives 3253 21 [] := by
  have table : words1205.filter (fun w => compatible w 3253) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3257 (parent : Alternatives 3241 21 words3241) :
    Alternatives 3257 21 [15670035093223, 15670035101383] := by
  have table : words3241.filter (fun w => compatible w 3257) = [15670035093223, 15670035101383] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3271 (parent : Alternatives 3267 21 words3267) :
    Alternatives 3271 21 [] := by
  have table : words3267.filter (fun w => compatible w 3271) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3275 (parent : Alternatives 3267 21 words3267) :
    Alternatives 3275 21 [] := by
  have table : words3267.filter (fun w => compatible w 3275) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3277 (parent : Alternatives 3276 21 words3276) :
    Alternatives 3277 21 [] := by
  have table : words3276.filter (fun w => compatible w 3277) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
