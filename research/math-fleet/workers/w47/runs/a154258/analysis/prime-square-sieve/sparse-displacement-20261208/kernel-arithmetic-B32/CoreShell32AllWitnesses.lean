module
prelude
public import CoreShell32Cover000
public import CoreShell32Cover016
public import CoreShell32Cover032
public import CoreShell32Cover048
public import CoreShell32Cover064
public import CoreShell32Cover080
public import CoreShell32Cover096
public import CoreShell32Cover112
public import CoreShell32Cover128
public import CoreShell32Cover144
public import CoreShell32Cover160
public import CoreShell32Cover176
public import CoreShell32Cover192
public import CoreShell32Cover208
public import CoreShell32Cover224
public import CoreShell32Cover240
public import CoreShell32Cover256
public import CoreShell32Cover272
public import CoreShell32Cover288
public import CoreShell32Cover304
public import CoreShell32Cover320
public import CoreShell32Cover336
public import CoreShell32Cover352

@[expose] public section
namespace A154258.CoreShell32
theorem all_rows : Covers 0 355 :=
  (cover_join (cover_join (cover_join (cover_join cover000 cover016) (cover_join cover032 (cover_join cover048 cover064))) (cover_join (cover_join cover080 (cover_join cover096 cover112)) (cover_join cover128 (cover_join cover144 cover160)))) (cover_join (cover_join (cover_join cover176 (cover_join cover192 cover208)) (cover_join cover224 (cover_join cover240 cover256))) (cover_join (cover_join cover272 (cover_join cover288 cover304)) (cover_join cover320 (cover_join cover336 cover352)))))

theorem every_eligible_pair {i j : Nat} (h : Eligible i j) : Witness i j :=
  all_rows i (Nat.zero_le _) (eligible_bounds h).1 j h

#print axioms every_eligible_pair

end A154258.CoreShell32
