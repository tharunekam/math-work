import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree5696831963 : Cert := (.cap 23334223720451 [])
private theorem member5696831963 : ExtendsTo22 5696831963 :=
  covers_checked (by decide) tree5696831963 (by decide +kernel)

private def tree5698074807 : Cert := (.cap 23339314409824 [])
private theorem member5698074807 : ExtendsTo22 5698074807 :=
  covers_checked (by decide) tree5698074807 (by decide +kernel)

private def tree5783134647 : Cert := (.cap 23687719514148 [])
private theorem member5783134647 : ExtendsTo22 5783134647 :=
  covers_checked (by decide) tree5783134647 (by decide +kernel)

private def tree5812349723 : Cert := (.cap 23807384466020 [[2,9]])
private theorem member5812349723 : ExtendsTo22 5812349723 :=
  covers_checked (by decide) tree5812349723 (by decide +kernel)

private def tree5818640795 : Cert := (.cap 23833152696908 [[2,9]])
private theorem member5818640795 : ExtendsTo22 5818640795 :=
  covers_checked (by decide) tree5818640795 (by decide +kernel)

private def tree5822144951 : Cert := (.cap 32643598741520 [])
private theorem member5822144951 : ExtendsTo22 5822144951 :=
  covers_checked (by decide) tree5822144951 (by decide +kernel)

private def tree5822661047 : Cert := (.cap 32645712670736 [])
private theorem member5822661047 : ExtendsTo22 5822661047 :=
  covers_checked (by decide) tree5822661047 (by decide +kernel)

private def tree5822661083 : Cert := (.cap 32645712820226 [])
private theorem member5822661083 : ExtendsTo22 5822661083 :=
  covers_checked (by decide) tree5822661083 (by decide +kernel)

private def tree5826009659 : Cert := (.fork 2 (.cap 23863335564576 []) (.fork 5 (.cap 23863335564548 []) (.fork 8 (.cap 23863335564324 []) (.fork 10 (.cap 23863335563556 []) (.hit 23863335564580)))))
private theorem member5826009659 : ExtendsTo22 5826009659 :=
  covers_checked (by decide) tree5826009659 (by decide +kernel)

private def tree5830195383 : Cert := (.cap 23880480289056 [])
private theorem member5830195383 : ExtendsTo22 5830195383 :=
  covers_checked (by decide) tree5830195383 (by decide +kernel)

private def tree5830271451 : Cert := (.cap 23880791863300 [])
private theorem member5830271451 : ExtendsTo22 5830271451 :=
  covers_checked (by decide) tree5830271451 (by decide +kernel)

private def tree5830271901 : Cert := (.cap 23880793706629 [])
private theorem member5830271901 : ExtendsTo22 5830271901 :=
  covers_checked (by decide) tree5830271901 (by decide +kernel)

private def tree5830308059 : Cert := (.cap 32677034834176 [])
private theorem member5830308059 : ExtendsTo22 5830308059 :=
  covers_checked (by decide) tree5830308059 (by decide +kernel)

private def tree5830324443 : Cert := (.cap 23881008918784 [])
private theorem member5830324443 : ExtendsTo22 5830324443 :=
  covers_checked (by decide) tree5830324443 (by decide +kernel)

private def tree5830325366 : Cert := (.cap 23881012701472 [])
private theorem member5830325366 : ExtendsTo22 5830325366 :=
  covers_checked (by decide) tree5830325366 (by decide +kernel)

private def tree5830525403 : Cert := (.cap 23881832050690 [])
private theorem member5830525403 : ExtendsTo22 5830525403 :=
  covers_checked (by decide) tree5830525403 (by decide +kernel)

private def tree5830824155 : Cert := (.cap 23883055741186 [])
private theorem member5830824155 : ExtendsTo22 5830824155 :=
  covers_checked (by decide) tree5830824155 (by decide +kernel)

private def tree5830832219 : Cert := (.cap 23883088772352 [])
private theorem member5830832219 : ExtendsTo22 5830832219 :=
  covers_checked (by decide) tree5830832219 (by decide +kernel)

private def tree5831016923 : Cert := (.cap 23883845318658 [])
private theorem member5831016923 : ExtendsTo22 5831016923 :=
  covers_checked (by decide) tree5831016923 (by decide +kernel)

private def tree5961824619 : Cert := (.cap 24419633639452 [])
private theorem member5961824619 : ExtendsTo22 5961824619 :=
  covers_checked (by decide) tree5961824619 (by decide +kernel)

private def tree5996480231 : Cert := (.fork 1 (.cap 24561583026252 []) (.fork 2 (.cap 24561583026250 []) (.fork 3 (.cap 24561583026246 []) (.fork 6 (.cap 24561583026190 []) (.hit 24561583026254)))))
private theorem member5996480231 : ExtendsTo22 5996480231 :=
  covers_checked (by decide) tree5996480231 (by decide +kernel)

private def tree6009226167 : Cert := (.cap 24613790380034 [])
private theorem member6009226167 : ExtendsTo22 6009226167 :=
  covers_checked (by decide) tree6009226167 (by decide +kernel)

private def tree6009242471 : Cert := (.cap 24613857162242 [])
private theorem member6009242471 : ExtendsTo22 6009242471 :=
  covers_checked (by decide) tree6009242471 (by decide +kernel)

private def tree6023471543 : Cert := (.cap 24672139440657 [])
private theorem member6023471543 : ExtendsTo22 6023471543 :=
  covers_checked (by decide) tree6023471543 (by decide +kernel)

theorem expand006 : Every ExtendsTo22 suffix006 := by
  intro w listed
  simp only [suffix006,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member5696831963
  · exact member5698074807
  · exact member5783134647
  · exact member5812349723
  · exact member5818640795
  · exact member5822144951
  · exact member5822661047
  · exact member5822661083
  · exact member5826009659
  · exact member5830195383
  · exact member5830271451
  · exact member5830271901
  · exact member5830308059
  · exact member5830324443
  · exact member5830325366
  · exact member5830525403
  · exact member5830824155
  · exact member5830832219
  · exact member5831016923
  · exact member5961824619
  · exact member5996480231
  · exact member6009226167
  · exact member6009242471
  · exact member6023471543

#print axioms expand006
end Erdos142Interval90.SparseMidpoint.FourSites
