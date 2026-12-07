import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7977742701 : Cert := (.cap 32676834103572 [])
private theorem member7977742701 : ExtendsTo22 7977742701 :=
  covers_checked (by decide) tree7977742701 (by decide +kernel)

private def tree7977742702 : Cert := (.cap 32676834107665 [])
private theorem member7977742702 : ExtendsTo22 7977742702 :=
  covers_checked (by decide) tree7977742702 (by decide +kernel)

private def tree7977752667 : Cert := (.cap 32676874927136 [])
private theorem member7977752667 : ExtendsTo22 7977752667 :=
  covers_checked (by decide) tree7977752667 (by decide +kernel)

private def tree7977753117 : Cert := (.fork 2 (.cap 32676876767648 []) (.fork 5 (.cap 32676876767620 []) (.fork 7 (.cap 32676876767524 []) (.fork 8 (.cap 32676876767396 []) (.hit 32676876767652)))))
private theorem member7977753117 : ExtendsTo22 7977753117 :=
  covers_checked (by decide) tree7977753117 (by decide +kernel)

private def tree7977754971 : Cert := (.cap 32676884363268 [])
private theorem member7977754971 : ExtendsTo22 7977754971 :=
  covers_checked (by decide) tree7977754971 (by decide +kernel)

private def tree7977755421 : Cert := (.cap 32676886204549 [])
private theorem member7977755421 : ExtendsTo22 7977755421 :=
  covers_checked (by decide) tree7977755421 (by decide +kernel)

private def tree7977775323 : Cert := (.cap 32677034834176 [])
private theorem member7977775323 : ExtendsTo22 7977775323 :=
  covers_checked (by decide) tree7977775323 (by decide +kernel)

private def tree7977777307 : Cert := (.cap 32676975849792 [])
private theorem member7977777307 : ExtendsTo22 7977777307 :=
  covers_checked (by decide) tree7977777307 (by decide +kernel)

private def tree7977777369 : Cert := (.cap 32676976103684 [])
private theorem member7977777369 : ExtendsTo22 7977777369 :=
  covers_checked (by decide) tree7977777369 (by decide +kernel)

private def tree7977783515 : Cert := (.cap 32677034834176 [])
private theorem member7977783515 : ExtendsTo22 7977783515 :=
  covers_checked (by decide) tree7977783515 (by decide +kernel)

private def tree7977785499 : Cert := (.cap 32677009404288 [])
private theorem member7977785499 : ExtendsTo22 7977785499 :=
  covers_checked (by decide) tree7977785499 (by decide +kernel)

private def tree7977785561 : Cert := (.cap 32677009658116 [])
private theorem member7977785561 : ExtendsTo22 7977785561 :=
  covers_checked (by decide) tree7977785561 (by decide +kernel)

private def tree7977787611 : Cert := (.cap 32677034834180 [[2,24]])
private theorem member7977787611 : ExtendsTo22 7977787611 :=
  covers_checked (by decide) tree7977787611 (by decide +kernel)

private def tree7977789591 : Cert := (.cap 32677026164996 [])
private theorem member7977789591 : ExtendsTo22 7977789591 :=
  covers_checked (by decide) tree7977789591 (by decide +kernel)

private def tree7977789595 : Cert := (.cap 32677026181380 [])
private theorem member7977789595 : ExtendsTo22 7977789595 :=
  covers_checked (by decide) tree7977789595 (by decide +kernel)

private def tree7977789597 : Cert := (.cap 32677026189700 [])
private theorem member7977789597 : ExtendsTo22 7977789597 :=
  covers_checked (by decide) tree7977789597 (by decide +kernel)

private def tree7977789645 : Cert := (.cap 32677026386244 [])
private theorem member7977789645 : ExtendsTo22 7977789645 :=
  covers_checked (by decide) tree7977789645 (by decide +kernel)

private def tree7977789657 : Cert := (.cap 32677026435333 [])
private theorem member7977789657 : ExtendsTo22 7977789657 :=
  covers_checked (by decide) tree7977789657 (by decide +kernel)

private def tree7977789660 : Cert := (.cap 32677026447620 [])
private theorem member7977789660 : ExtendsTo22 7977789660 :=
  covers_checked (by decide) tree7977789660 (by decide +kernel)

private def tree7977791579 : Cert := (.cap 32677034835200 [[10,11]])
private theorem member7977791579 : ExtendsTo22 7977791579 :=
  covers_checked (by decide) tree7977791579 (by decide +kernel)

private def tree7977791643 : Cert := (.cap 32677034834176 [])
private theorem member7977791643 : ExtendsTo22 7977791643 :=
  covers_checked (by decide) tree7977791643 (by decide +kernel)

private def tree7977791691 : Cert := (.cap 32677034834184 [[3,8]])
private theorem member7977791691 : ExtendsTo22 7977791691 :=
  covers_checked (by decide) tree7977791691 (by decide +kernel)

private def tree7977791699 : Cert := (.cap 32677034834176 [])
private theorem member7977791699 : ExtendsTo22 7977791699 :=
  covers_checked (by decide) tree7977791699 (by decide +kernel)

private def tree7977791705 : Cert := (.cap 32677034834180 [[2,13]])
private theorem member7977791705 : ExtendsTo22 7977791705 :=
  covers_checked (by decide) tree7977791705 (by decide +kernel)

theorem expand043 : Every ExtendsTo22 suffix043 := by
  intro w listed
  simp only [suffix043,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7977742701
  · exact member7977742702
  · exact member7977752667
  · exact member7977753117
  · exact member7977754971
  · exact member7977755421
  · exact member7977775323
  · exact member7977777307
  · exact member7977777369
  · exact member7977783515
  · exact member7977785499
  · exact member7977785561
  · exact member7977787611
  · exact member7977789591
  · exact member7977789595
  · exact member7977789597
  · exact member7977789645
  · exact member7977789657
  · exact member7977789660
  · exact member7977791579
  · exact member7977791643
  · exact member7977791691
  · exact member7977791699
  · exact member7977791705

#print axioms expand043
end Erdos142Interval90.SparseMidpoint.FourSites
