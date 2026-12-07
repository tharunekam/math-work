import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7755389499 : Cert := (.cap 31766075389188 [])
private theorem member7755389499 : ExtendsTo22 7755389499 :=
  covers_checked (by decide) tree7755389499 (by decide +kernel)

private def tree7759649883 : Cert := (.cap 31783525923968 [])
private theorem member7759649883 : ExtendsTo22 7759649883 :=
  covers_checked (by decide) tree7759649883 (by decide +kernel)

private def tree7759652637 : Cert := (.cap 31783537201345 [])
private theorem member7759652637 : ExtendsTo22 7759652637 :=
  covers_checked (by decide) tree7759652637 (by decide +kernel)

private def tree7759684059 : Cert := (.cap 31783665905732 [])
private theorem member7759684059 : ExtendsTo22 7759684059 :=
  covers_checked (by decide) tree7759684059 (by decide +kernel)

private def tree7759687899 : Cert := (.cap 31783681636352 [])
private theorem member7759687899 : ExtendsTo22 7759687899 :=
  covers_checked (by decide) tree7759687899 (by decide +kernel)

private def tree7759688139 : Cert := (.cap 31783682617352 [])
private theorem member7759688139 : ExtendsTo22 7759688139 :=
  covers_checked (by decide) tree7759688139 (by decide +kernel)

private def tree7759701358 : Cert := (.cap 31783736762900 [])
private theorem member7759701358 : ExtendsTo22 7759701358 :=
  covers_checked (by decide) tree7759701358 (by decide +kernel)

private def tree7759704423 : Cert := (.cap 31783749318184 [[5,9]])
private theorem member7759704423 : ExtendsTo22 7759704423 :=
  covers_checked (by decide) tree7759704423 (by decide +kernel)

private def tree7759704427 : Cert := (.cap 31783749332993 [])
private theorem member7759704427 : ExtendsTo22 7759704427 :=
  covers_checked (by decide) tree7759704427 (by decide +kernel)

private def tree7759704429 : Cert := (.cap 31783749341188 [])
private theorem member7759704429 : ExtendsTo22 7759704429 :=
  covers_checked (by decide) tree7759704429 (by decide +kernel)

private def tree7759704430 : Cert := (.cap 31783749345808 [])
private theorem member7759704430 : ExtendsTo22 7759704430 :=
  covers_checked (by decide) tree7759704430 (by decide +kernel)

private def tree7759705179 : Cert := (.cap 31783752415377 [[4,11]])
private theorem member7759705179 : ExtendsTo22 7759705179 :=
  covers_checked (by decide) tree7759705179 (by decide +kernel)

private def tree7759705198 : Cert := (.cap 31783752491536 [])
private theorem member7759705198 : ExtendsTo22 7759705198 :=
  covers_checked (by decide) tree7759705198 (by decide +kernel)

private def tree7759705206 : Cert := (.cap 31783752526352 [])
private theorem member7759705206 : ExtendsTo22 7759705206 :=
  covers_checked (by decide) tree7759705206 (by decide +kernel)

private def tree7759705390 : Cert := (.cap 31783753277968 [])
private theorem member7759705390 : ExtendsTo22 7759705390 :=
  covers_checked (by decide) tree7759705390 (by decide +kernel)

private def tree7759934523 : Cert := (.cap 31784691806721 [])
private theorem member7759934523 : ExtendsTo22 7759934523 :=
  covers_checked (by decide) tree7759934523 (by decide +kernel)

private def tree7759938011 : Cert := (.cap 31784706093184 [])
private theorem member7759938011 : ExtendsTo22 7759938011 :=
  covers_checked (by decide) tree7759938011 (by decide +kernel)

private def tree7759945947 : Cert := (.cap 31784738600960 [])
private theorem member7759945947 : ExtendsTo22 7759945947 :=
  covers_checked (by decide) tree7759945947 (by decide +kernel)

private def tree7760591031 : Cert := (.cap 31787380863000 [])
private theorem member7760591031 : ExtendsTo22 7760591031 :=
  covers_checked (by decide) tree7760591031 (by decide +kernel)

private def tree7760851127 : Cert := (.cap 31788446216232 [])
private theorem member7760851127 : ExtendsTo22 7760851127 :=
  covers_checked (by decide) tree7760851127 (by decide +kernel)

private def tree7763766605 : Cert := (.fork 2 (.cap 31800388016320 []) (.fork 6 (.cap 31800388016260 []) (.fork 7 (.cap 31800388016196 []) (.fork 11 (.cap 31800388014276 []) (.hit 31800388016324)))))
private theorem member7763766605 : ExtendsTo22 7763766605 :=
  covers_checked (by decide) tree7763766605 (by decide +kernel)

private def tree7763769705 : Cert := (.cap 31800400713733 [])
private theorem member7763769705 : ExtendsTo22 7763769705 :=
  covers_checked (by decide) tree7763769705 (by decide +kernel)

private def tree7791848685 : Cert := (.cap 31915412213773 [])
private theorem member7791848685 : ExtendsTo22 7791848685 :=
  covers_checked (by decide) tree7791848685 (by decide +kernel)

private def tree7799069579 : Cert := (.cap 31944988995665 [])
private theorem member7799069579 : ExtendsTo22 7799069579 :=
  covers_checked (by decide) tree7799069579 (by decide +kernel)

theorem expand029 : Every ExtendsTo22 suffix029 := by
  intro w listed
  simp only [suffix029,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7755389499
  · exact member7759649883
  · exact member7759652637
  · exact member7759684059
  · exact member7759687899
  · exact member7759688139
  · exact member7759701358
  · exact member7759704423
  · exact member7759704427
  · exact member7759704429
  · exact member7759704430
  · exact member7759705179
  · exact member7759705198
  · exact member7759705206
  · exact member7759705390
  · exact member7759934523
  · exact member7759938011
  · exact member7759945947
  · exact member7760591031
  · exact member7760851127
  · exact member7763766605
  · exact member7763769705
  · exact member7791848685
  · exact member7799069579

#print axioms expand029
end Erdos142Interval90.SparseMidpoint.FourSites
