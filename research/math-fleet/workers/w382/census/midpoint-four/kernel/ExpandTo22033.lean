import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7940720695 : Cert := (.fork 3 (.cap 32525191967136 []) (.fork 5 (.cap 32525191967112 []) (.fork 7 (.cap 32525191967016 []) (.fork 8 (.cap 32525191966888 []) (.hit 32525191967144)))))
private theorem member7940720695 : ExtendsTo22 7940720695 :=
  covers_checked (by decide) tree7940720695 (by decide +kernel)

private def tree7944237275 : Cert := (.cap 32677034834176 [])
private theorem member7944237275 : ExtendsTo22 7944237275 :=
  covers_checked (by decide) tree7944237275 (by decide +kernel)

private def tree7948504686 : Cert := (.cap 32557075194021 [[0,7]])
private theorem member7948504686 : ExtendsTo22 7948504686 :=
  covers_checked (by decide) tree7948504686 (by decide +kernel)

private def tree7948504694 : Cert := (.cap 32557075228841 [[0,7],[5,11]])
private theorem member7948504694 : ExtendsTo22 7948504694 :=
  covers_checked (by decide) tree7948504694 (by decide +kernel)

private def tree7952851383 : Cert := (.cap 32643598741504 [])
private theorem member7952851383 : ExtendsTo22 7952851383 :=
  covers_checked (by decide) tree7952851383 (by decide +kernel)

private def tree7952884151 : Cert := (.cap 32575013482496 [])
private theorem member7952884151 : ExtendsTo22 7952884151 :=
  covers_checked (by decide) tree7952884151 (by decide +kernel)

private def tree7952885047 : Cert := (.cap 32575017153056 [])
private theorem member7952885047 : ExtendsTo22 7952885047 :=
  covers_checked (by decide) tree7952885047 (by decide +kernel)

private def tree7953044391 : Cert := (.cap 32575669825548 [])
private theorem member7953044391 : ExtendsTo22 7953044391 :=
  covers_checked (by decide) tree7953044391 (by decide +kernel)

private def tree7953301943 : Cert := (.cap 32576724758536 [])
private theorem member7953301943 : ExtendsTo22 7953301943 :=
  covers_checked (by decide) tree7953301943 (by decide +kernel)

private def tree7953301979 : Cert := (.cap 32576724908034 [])
private theorem member7953301979 : ExtendsTo22 7953301979 :=
  covers_checked (by decide) tree7953301979 (by decide +kernel)

private def tree7953302382 : Cert := (.cap 32576726556676 [])
private theorem member7953302382 : ExtendsTo22 7953302382 :=
  covers_checked (by decide) tree7953302382 (by decide +kernel)

private def tree7953302941 : Cert := (.cap 32576728848384 [])
private theorem member7953302941 : ExtendsTo22 7953302941 :=
  covers_checked (by decide) tree7953302941 (by decide +kernel)

private def tree7953367479 : Cert := (.cap 32645712670720 [])
private theorem member7953367479 : ExtendsTo22 7953367479 :=
  covers_checked (by decide) tree7953367479 (by decide +kernel)

private def tree7953367515 : Cert := (.cap 32645712820224 [])
private theorem member7953367515 : ExtendsTo22 7953367515 :=
  covers_checked (by decide) tree7953367515 (by decide +kernel)

private def tree7953368477 : Cert := (.cap 32576997283841 [])
private theorem member7953368477 : ExtendsTo22 7953368477 :=
  covers_checked (by decide) tree7953368477 (by decide +kernel)

private def tree7953371502 : Cert := (.cap 32577009672196 [])
private theorem member7953371502 : ExtendsTo22 7953371502 :=
  covers_checked (by decide) tree7953371502 (by decide +kernel)

private def tree7953371610 : Cert := (.cap 32577010116864 [])
private theorem member7953371610 : ExtendsTo22 7953371610 :=
  covers_checked (by decide) tree7953371610 (by decide +kernel)

private def tree7953916343 : Cert := (.cap 32579241340960 [])
private theorem member7953916343 : ExtendsTo22 7953916343 :=
  covers_checked (by decide) tree7953916343 (by decide +kernel)

private def tree7954060007 : Cert := (.fork 3 (.fork 1 (.cap 32579829788948 []) (.fork 2 (.cap 32579829788946 []) (.fork 4 (.cap 32579829788934 []) (.fork 8 (.cap 32579829788694 []) (.hit 32579829788950))))) (.cap 32579829788702 [[1,2,4]]))
private theorem member7954060007 : ExtendsTo22 7954060007 :=
  covers_checked (by decide) tree7954060007 (by decide +kernel)

private def tree7954186715 : Cert := (.cap 32580348786756 [])
private theorem member7954186715 : ExtendsTo22 7954186715 :=
  covers_checked (by decide) tree7954186715 (by decide +kernel)

private def tree7954851127 : Cert := (.cap 32583070216232 [])
private theorem member7954851127 : ExtendsTo22 7954851127 :=
  covers_checked (by decide) tree7954851127 (by decide +kernel)

private def tree7954866615 : Cert := (.cap 32583133655080 [])
private theorem member7954866615 : ExtendsTo22 7954866615 :=
  covers_checked (by decide) tree7954866615 (by decide +kernel)

private def tree7954974007 : Cert := (.cap 32583573533218 [])
private theorem member7954974007 : ExtendsTo22 7954974007 :=
  covers_checked (by decide) tree7954974007 (by decide +kernel)

private def tree7954974011 : Cert := (.cap 32583573549600 [])
private theorem member7954974011 : ExtendsTo22 7954974011 :=
  covers_checked (by decide) tree7954974011 (by decide +kernel)

theorem expand033 : Every ExtendsTo22 suffix033 := by
  intro w listed
  simp only [suffix033,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7940720695
  · exact member7944237275
  · exact member7948504686
  · exact member7948504694
  · exact member7952851383
  · exact member7952884151
  · exact member7952885047
  · exact member7953044391
  · exact member7953301943
  · exact member7953301979
  · exact member7953302382
  · exact member7953302941
  · exact member7953367479
  · exact member7953367515
  · exact member7953368477
  · exact member7953371502
  · exact member7953371610
  · exact member7953916343
  · exact member7954060007
  · exact member7954186715
  · exact member7954851127
  · exact member7954866615
  · exact member7954974007
  · exact member7954974011

#print axioms expand033
end Erdos142Interval90.SparseMidpoint.FourSites
