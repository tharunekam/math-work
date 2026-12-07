import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers1255 (parent : Alternatives 1191 21 words1191) :
    Alternatives 1255 21 [] := by
  have table : words1191.filter (fun w => compatible w 1255) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1261 (parent : Alternatives 1133 21 words1133) :
    Alternatives 1261 21 [] := by
  have table : words1133.filter (fun w => compatible w 1261) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1335 (parent : Alternatives 311 21 words311) :
    Alternatives 1335 21 [] := by
  have table : words311.filter (fun w => compatible w 1335) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1339 (parent : Alternatives 1337 21 words1337) :
    Alternatives 1339 21 [] := by
  have table : words1337.filter (fun w => compatible w 1339) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1383 (parent : Alternatives 1351 21 words1351) :
    Alternatives 1383 21 [] := by
  have table : words1351.filter (fun w => compatible w 1383) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1387 (parent : Alternatives 1355 21 words1355) :
    Alternatives 1387 21 [] := by
  have table : words1355.filter (fun w => compatible w 1387) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1389 (parent : Alternatives 1133 21 words1133) :
    Alternatives 1389 21 [] := by
  have table : words1133.filter (fun w => compatible w 1389) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1390 (parent : Alternatives 1358 21 words1358) :
    Alternatives 1390 21 [] := by
  have table : words1358.filter (fun w => compatible w 1390) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1437 (parent : Alternatives 1181 21 words1181) :
    Alternatives 1437 21 [] := by
  have table : words1181.filter (fun w => compatible w 1437) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1447 (parent : Alternatives 1191 21 words1191) :
    Alternatives 1447 21 [] := by
  have table : words1191.filter (fun w => compatible w 1447) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1453 (parent : Alternatives 1325 21 words1325) :
    Alternatives 1453 21 [] := by
  have table : words1325.filter (fun w => compatible w 1453) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1461 (parent : Alternatives 1205 21 words1205) :
    Alternatives 1461 21 [] := by
  have table : words1205.filter (fun w => compatible w 1461) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1465 (parent : Alternatives 1337 21 words1337) :
    Alternatives 1465 21 [26953990067869] := by
  have table : words1337.filter (fun w => compatible w 1465) = [26953990067869] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1479 (parent : Alternatives 1351 21 words1351) :
    Alternatives 1479 21 [] := by
  have table : words1351.filter (fun w => compatible w 1479) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1483 (parent : Alternatives 1355 21 words1355) :
    Alternatives 1483 21 [9975447871927, 12098616761581] := by
  have table : words1355.filter (fun w => compatible w 1483) = [9975447871927, 12098616761581] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1485 (parent : Alternatives 461 21 words461) :
    Alternatives 1485 21 [] := by
  have table : words461.filter (fun w => compatible w 1485) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
