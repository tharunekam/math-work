import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7955108711 : Cert := (.cap 32584125280270 [])
private theorem member7955108711 : ExtendsTo22 7955108711 :=
  covers_checked (by decide) tree7955108711 (by decide +kernel)

private def tree7955140967 : Cert := (.cap 32584257400844 [])
private theorem member7955140967 : ExtendsTo22 7955140967 :=
  covers_checked (by decide) tree7955140967 (by decide +kernel)

private def tree7955236653 : Cert := (.cap 32584649331756 [[5,10]])
private theorem member7955236653 : ExtendsTo22 7955236653 :=
  covers_checked (by decide) tree7955236653 (by decide +kernel)

private def tree7955239271 : Cert := (.cap 32584660054030 [])
private theorem member7955239271 : ExtendsTo22 7955239271 :=
  covers_checked (by decide) tree7955239271 (by decide +kernel)

private def tree7955239781 : Cert := (.cap 32584662142990 [])
private theorem member7955239781 : ExtendsTo22 7955239781 :=
  covers_checked (by decide) tree7955239781 (by decide +kernel)

private def tree7955366766 : Cert := (.cap 32585182273550 [])
private theorem member7955366766 : ExtendsTo22 7955366766 :=
  covers_checked (by decide) tree7955366766 (by decide +kernel)

private def tree7955382711 : Cert := (.cap 32585247584296 [])
private theorem member7955382711 : ExtendsTo22 7955382711 :=
  covers_checked (by decide) tree7955382711 (by decide +kernel)

private def tree7955382747 : Cert := (.cap 32585247733763 [])
private theorem member7955382747 : ExtendsTo22 7955382747 :=
  covers_checked (by decide) tree7955382747 (by decide +kernel)

private def tree7955383709 : Cert := (.cap 32585251672096 [])
private theorem member7955383709 : ExtendsTo22 7955383709 :=
  covers_checked (by decide) tree7955383709 (by decide +kernel)

private def tree7955383757 : Cert := (.cap 32585251868932 [])
private theorem member7955383757 : ExtendsTo22 7955383757 :=
  covers_checked (by decide) tree7955383757 (by decide +kernel)

private def tree7955398967 : Cert := (.cap 32585314168872 [])
private theorem member7955398967 : ExtendsTo22 7955398967 :=
  covers_checked (by decide) tree7955398967 (by decide +kernel)

private def tree7955398971 : Cert := (.cap 32585314185250 [])
private theorem member7955398971 : ExtendsTo22 7955398971 :=
  covers_checked (by decide) tree7955398971 (by decide +kernel)

private def tree7955399003 : Cert := (.cap 32585314318466 [])
private theorem member7955399003 : ExtendsTo22 7955399003 :=
  covers_checked (by decide) tree7955399003 (by decide +kernel)

private def tree7955399015 : Cert := (.cap 32585314365452 [])
private theorem member7955399015 : ExtendsTo22 7955399015 :=
  covers_checked (by decide) tree7955399015 (by decide +kernel)

private def tree7955399019 : Cert := (.cap 32585314382086 [])
private theorem member7955399019 : ExtendsTo22 7955399019 :=
  covers_checked (by decide) tree7955399019 (by decide +kernel)

private def tree7955399021 : Cert := (.cap 32585314390020 [])
private theorem member7955399021 : ExtendsTo22 7955399021 :=
  covers_checked (by decide) tree7955399021 (by decide +kernel)

private def tree7955399022 : Cert := (.cap 32585314394116 [])
private theorem member7955399022 : ExtendsTo22 7955399022 :=
  covers_checked (by decide) tree7955399022 (by decide +kernel)

private def tree7955399027 : Cert := (.cap 32585314416650 [])
private theorem member7955399027 : ExtendsTo22 7955399027 :=
  covers_checked (by decide) tree7955399027 (by decide +kernel)

private def tree7955399965 : Cert := (.cap 32585318256800 [])
private theorem member7955399965 : ExtendsTo22 7955399965 :=
  covers_checked (by decide) tree7955399965 (by decide +kernel)

private def tree7955745693 : Cert := (.cap 32586734358596 [])
private theorem member7955745693 : ExtendsTo22 7955745693 :=
  covers_checked (by decide) tree7955745693 (by decide +kernel)

private def tree7955875694 : Cert := (.fork 1 (.cap 32587266842668 []) (.fork 2 (.cap 32587266842666 []) (.fork 3 (.cap 32587266842662 []) (.fork 5 (.cap 32587266842638 []) (.hit 32587266842670)))))
private theorem member7955875694 : ExtendsTo22 7955875694 :=
  covers_checked (by decide) tree7955875694 (by decide +kernel)

private def tree7955879654 : Cert := (.fork 3 (.fork 1 (.cap 32587283063076 []) (.fork 2 (.cap 32587283063074 []) (.fork 5 (.cap 32587283063046 []) (.fork 8 (.cap 32587283062822 []) (.hit 32587283063078))))) (.fork 1 (.cap 32587283062828 []) (.fork 2 (.cap 32587283062826 []) (.fork 5 (.cap 32587283062798 []) (.hit 32587283062830)))))
private theorem member7955879654 : ExtendsTo22 7955879654 :=
  covers_checked (by decide) tree7955879654 (by decide +kernel)

private def tree7955882423 : Cert := (.cap 32587294404648 [])
private theorem member7955882423 : ExtendsTo22 7955882423 :=
  covers_checked (by decide) tree7955882423 (by decide +kernel)

private def tree7956005303 : Cert := (.cap 32587797721250 [])
private theorem member7956005303 : ExtendsTo22 7956005303 :=
  covers_checked (by decide) tree7956005303 (by decide +kernel)

theorem expand034 : Every ExtendsTo22 suffix034 := by
  intro w listed
  simp only [suffix034,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7955108711
  · exact member7955140967
  · exact member7955236653
  · exact member7955239271
  · exact member7955239781
  · exact member7955366766
  · exact member7955382711
  · exact member7955382747
  · exact member7955383709
  · exact member7955383757
  · exact member7955398967
  · exact member7955398971
  · exact member7955399003
  · exact member7955399015
  · exact member7955399019
  · exact member7955399021
  · exact member7955399022
  · exact member7955399027
  · exact member7955399965
  · exact member7955745693
  · exact member7955875694
  · exact member7955879654
  · exact member7955882423
  · exact member7956005303

#print axioms expand034
end Erdos142Interval90.SparseMidpoint.FourSites
