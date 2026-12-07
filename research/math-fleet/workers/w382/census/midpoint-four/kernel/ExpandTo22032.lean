import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7929793949 : Cert := (.cap 32480436015264 [])
private theorem member7929793949 : ExtendsTo22 7929793949 :=
  covers_checked (by decide) tree7929793949 (by decide +kernel)

private def tree7930585527 : Cert := (.cap 32483678318630 [])
private theorem member7930585527 : ExtendsTo22 7930585527 :=
  covers_checked (by decide) tree7930585527 (by decide +kernel)

private def tree7930587549 : Cert := (.cap 32483686600900 [])
private theorem member7930587549 : ExtendsTo22 7930587549 :=
  covers_checked (by decide) tree7930587549 (by decide +kernel)

private def tree7930618167 : Cert := (.cap 32483812012196 [])
private theorem member7930618167 : ExtendsTo22 7930618167 :=
  covers_checked (by decide) tree7930618167 (by decide +kernel)

private def tree7930618171 : Cert := (.cap 32483812028549 [])
private theorem member7930618171 : ExtendsTo22 7930618171 :=
  covers_checked (by decide) tree7930618171 (by decide +kernel)

private def tree7930775406 : Cert := (.cap 32484456062989 [])
private theorem member7930775406 : ExtendsTo22 7930775406 :=
  covers_checked (by decide) tree7930775406 (by decide +kernel)

private def tree7930777308 : Cert := (.cap 32484463853585 [])
private theorem member7930777308 : ExtendsTo22 7930777308 :=
  covers_checked (by decide) tree7930777308 (by decide +kernel)

private def tree7930839479 : Cert := (.cap 32484718506146 [])
private theorem member7930839479 : ExtendsTo22 7930839479 :=
  covers_checked (by decide) tree7930839479 (by decide +kernel)

private def tree7930839515 : Cert := (.cap 32484718655521 [])
private theorem member7930839515 : ExtendsTo22 7930839515 :=
  covers_checked (by decide) tree7930839515 (by decide +kernel)

private def tree7930840430 : Cert := (.cap 32484722401836 [[5,9]])
private theorem member7930840430 : ExtendsTo22 7930840430 :=
  covers_checked (by decide) tree7930840430 (by decide +kernel)

private def tree7930840526 : Cert := (.cap 32484722794556 [[2,3,4,5]])
private theorem member7930840526 : ExtendsTo22 7930840526 :=
  covers_checked (by decide) tree7930840526 (by decide +kernel)

private def tree7930841501 : Cert := (.cap 32484726788288 [])
private theorem member7930841501 : ExtendsTo22 7930841501 :=
  covers_checked (by decide) tree7930841501 (by decide +kernel)

private def tree7930842524 : Cert := (.cap 32484730978432 [])
private theorem member7930842524 : ExtendsTo22 7930842524 :=
  covers_checked (by decide) tree7930842524 (by decide +kernel)

private def tree7933905181 : Cert := (.fork 5 (.cap 32497275623616 []) (.fork 6 (.cap 32497275623584 []) (.fork 7 (.cap 32497275623520 []) (.fork 11 (.cap 32497275621600 []) (.hit 32497275623648)))))
private theorem member7933905181 : ExtendsTo22 7933905181 :=
  covers_checked (by decide) tree7933905181 (by decide +kernel)

private def tree7936074167 : Cert := (.cap 32643598741504 [])
private theorem member7936074167 : ExtendsTo22 7936074167 :=
  covers_checked (by decide) tree7936074167 (by decide +kernel)

private def tree7936108727 : Cert := (.cap 32506301346050 [])
private theorem member7936108727 : ExtendsTo22 7936108727 :=
  covers_checked (by decide) tree7936108727 (by decide +kernel)

private def tree7936108781 : Cert := (.cap 32506301568260 [])
private theorem member7936108781 : ExtendsTo22 7936108781 :=
  covers_checked (by decide) tree7936108781 (by decide +kernel)

private def tree7936383543 : Cert := (.cap 32507426992388 [])
private theorem member7936383543 : ExtendsTo22 7936383543 :=
  covers_checked (by decide) tree7936383543 (by decide +kernel)

private def tree7936590263 : Cert := (.cap 32645712670720 [])
private theorem member7936590263 : ExtendsTo22 7936590263 :=
  covers_checked (by decide) tree7936590263 (by decide +kernel)

private def tree7936590299 : Cert := (.cap 32645712820240 [])
private theorem member7936590299 : ExtendsTo22 7936590299 :=
  covers_checked (by decide) tree7936590299 (by decide +kernel)

private def tree7939938875 : Cert := (.fork 7 (.fork 2 (.cap 32521989633312 []) (.fork 5 (.cap 32521989633284 []) (.fork 8 (.cap 32521989633060 []) (.fork 10 (.cap 32521989632292 []) (.hit 32521989633316))))) (.cap 32521989632416 []))
private theorem member7939938875 : ExtendsTo22 7939938875 :=
  covers_checked (by decide) tree7939938875 (by decide +kernel)

private def tree7940196535 : Cert := (.cap 32523045007752 [])
private theorem member7940196535 : ExtendsTo22 7940196535 :=
  covers_checked (by decide) tree7940196535 (by decide +kernel)

private def tree7940688055 : Cert := (.cap 32525058273544 [])
private theorem member7940688055 : ExtendsTo22 7940688055 :=
  covers_checked (by decide) tree7940688055 (by decide +kernel)

private def tree7940718775 : Cert := (.cap 32525184103176 [])
private theorem member7940718775 : ExtendsTo22 7940718775 :=
  covers_checked (by decide) tree7940718775 (by decide +kernel)

theorem expand032 : Every ExtendsTo22 suffix032 := by
  intro w listed
  simp only [suffix032,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7929793949
  · exact member7930585527
  · exact member7930587549
  · exact member7930618167
  · exact member7930618171
  · exact member7930775406
  · exact member7930777308
  · exact member7930839479
  · exact member7930839515
  · exact member7930840430
  · exact member7930840526
  · exact member7930841501
  · exact member7930842524
  · exact member7933905181
  · exact member7936074167
  · exact member7936108727
  · exact member7936108781
  · exact member7936383543
  · exact member7936590263
  · exact member7936590299
  · exact member7939938875
  · exact member7940196535
  · exact member7940688055
  · exact member7940718775

#print axioms expand032
end Erdos142Interval90.SparseMidpoint.FourSites
