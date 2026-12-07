import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7332129005 : Cert := (.cap 30032400405569 [])
private theorem member7332129005 : ExtendsTo22 7332129005 :=
  covers_checked (by decide) tree7332129005 (by decide +kernel)

private def tree7332594615 : Cert := (.cap 30034307543041 [])
private theorem member7332594615 : ExtendsTo22 7332594615 :=
  covers_checked (by decide) tree7332594615 (by decide +kernel)

private def tree7332596539 : Cert := (.cap 30034315423745 [])
private theorem member7332596539 : ExtendsTo22 7332596539 :=
  covers_checked (by decide) tree7332596539 (by decide +kernel)

private def tree7332596595 : Cert := (.cap 30034315653123 [])
private theorem member7332596595 : ExtendsTo22 7332596595 :=
  covers_checked (by decide) tree7332596595 (by decide +kernel)

private def tree7334658999 : Cert := (.cap 30042763259971 [])
private theorem member7334658999 : ExtendsTo22 7334658999 :=
  covers_checked (by decide) tree7334658999 (by decide +kernel)

private def tree7334661021 : Cert := (.fork 0 (.cap 30042771542128 []) (.fork 4 (.cap 30042771542113 []) (.fork 5 (.cap 30042771542097 []) (.fork 6 (.cap 30042771542065 []) (.hit 30042771542129)))))
private theorem member7334661021 : ExtendsTo22 7334661021 :=
  covers_checked (by decide) tree7334661021 (by decide +kernel)

private def tree7348798391 : Cert := (.cap 30100678209537 [])
private theorem member7348798391 : ExtendsTo22 7348798391 :=
  covers_checked (by decide) tree7348798391 (by decide +kernel)

private def tree7348871607 : Cert := (.cap 30169697579529 [[3,36]])
private theorem member7348871607 : ExtendsTo22 7348871607 :=
  covers_checked (by decide) tree7348871607 (by decide +kernel)

private def tree7348904375 : Cert := (.cap 30101112320585 [[3,6,9]])
private theorem member7348904375 : ExtendsTo22 7348904375 :=
  covers_checked (by decide) tree7348904375 (by decide +kernel)

private def tree7349306295 : Cert := (.cap 30107053551617 [])
private theorem member7349306295 : ExtendsTo22 7349306295 :=
  covers_checked (by decide) tree7349306295 (by decide +kernel)

private def tree7349322167 : Cert := (.cap 30102823596553 [])
private theorem member7349322167 : ExtendsTo22 7349322167 :=
  covers_checked (by decide) tree7349322167 (by decide +kernel)

private def tree7349322203 : Cert := (.cap 30102823745547 [[3,11]])
private theorem member7349322203 : ExtendsTo22 7349322203 :=
  covers_checked (by decide) tree7349322203 (by decide +kernel)

private def tree7349322471 : Cert := (.cap 30102824841281 [])
private theorem member7349322471 : ExtendsTo22 7349322471 :=
  covers_checked (by decide) tree7349322471 (by decide +kernel)

private def tree7349322599 : Cert := (.cap 30102825365505 [])
private theorem member7349322599 : ExtendsTo22 7349322599 :=
  covers_checked (by decide) tree7349322599 (by decide +kernel)

private def tree7349322606 : Cert := (.cap 30102825394185 [])
private theorem member7349322606 : ExtendsTo22 7349322606 :=
  covers_checked (by decide) tree7349322606 (by decide +kernel)

private def tree7349322663 : Cert := (.cap 30102825627649 [])
private theorem member7349322663 : ExtendsTo22 7349322663 :=
  covers_checked (by decide) tree7349322663 (by decide +kernel)

private def tree7349387703 : Cert := (.cap 30103092032009 [])
private theorem member7349387703 : ExtendsTo22 7349387703 :=
  covers_checked (by decide) tree7349387703 (by decide +kernel)

private def tree7349387739 : Cert := (.cap 30103092178953 [])
private theorem member7349387739 : ExtendsTo22 7349387739 :=
  covers_checked (by decide) tree7349387739 (by decide +kernel)

private def tree7349391834 : Cert := (.cap 30103108952585 [])
private theorem member7349391834 : ExtendsTo22 7349391834 :=
  covers_checked (by decide) tree7349391834 (by decide +kernel)

private def tree7349677371 : Cert := (.cap 30104278512201 [[6,9]])
private theorem member7349677371 : ExtendsTo22 7349677371 :=
  covers_checked (by decide) tree7349677371 (by decide +kernel)

private def tree7349707191 : Cert := (.fork 0 (.cap 30104400654860 []) (.fork 2 (.cap 30104400654857 []) (.fork 3 (.cap 30104400654853 []) (.fork 9 (.cap 30104400654349 []) (.hit 30104400654861)))))
private theorem member7349707191 : ExtendsTo22 7349707191 :=
  covers_checked (by decide) tree7349707191 (by decide +kernel)

private def tree7349707227 : Cert := (.cap 30104400801801 [])
private theorem member7349707227 : ExtendsTo22 7349707227 :=
  covers_checked (by decide) tree7349707227 (by decide +kernel)

private def tree7349707677 : Cert := (.cap 30104402645065 [])
private theorem member7349707677 : ExtendsTo22 7349707677 :=
  covers_checked (by decide) tree7349707677 (by decide +kernel)

private def tree7349830583 : Cert := (.cap 30107053551617 [])
private theorem member7349830583 : ExtendsTo22 7349830583 :=
  covers_checked (by decide) tree7349830583 (by decide +kernel)

theorem expand018 : Every ExtendsTo22 suffix018 := by
  intro w listed
  simp only [suffix018,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7332129005
  · exact member7332594615
  · exact member7332596539
  · exact member7332596595
  · exact member7334658999
  · exact member7334661021
  · exact member7348798391
  · exact member7348871607
  · exact member7348904375
  · exact member7349306295
  · exact member7349322167
  · exact member7349322203
  · exact member7349322471
  · exact member7349322599
  · exact member7349322606
  · exact member7349322663
  · exact member7349387703
  · exact member7349387739
  · exact member7349391834
  · exact member7349677371
  · exact member7349707191
  · exact member7349707227
  · exact member7349707677
  · exact member7349830583

#print axioms expand018
end Erdos142Interval90.SparseMidpoint.FourSites
