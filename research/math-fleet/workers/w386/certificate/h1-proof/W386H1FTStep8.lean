import W386H1FTStep7
namespace W386H1FT
open W386Endpoint W40Rules W40Coloring W40Atoms
variable {v : Atom → Bool}
theorem p290 (h : Rules v units) : v a286 = false → v a528 = true → v a852 = false → v a106 = false → v a277 = true → v a541 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a513 = false := force (fun z => p39 h z)
  have t2 : v a441 = true := force (fun z => s35745 h z)
  have t3 : v a551 = false := force (fun z => s35750 h z)
  have t4 : v a398 = false := force (fun z => p190 h z)
  have t5 : v a368 = true := force (fun z => p26 h z)
  have t6 : v a478 = true := force (fun z => s13619 h z x6 t1)
  have t7 : v a511 = false := force (fun z => s18683 h t2 t6 z)
  have t8 : v a170 = true := force (fun z => s23898 h z t7 x5 t3)
  have t9 : v a584 = true := force (fun z => s29581 h t8 z)
  have t10 : v a944 = false := force (fun z => s29574 h t9 z)
  have t11 : v a280 = true := force (fun z => s29639 h x3 t0 z t10)
  have t12 : v a383 = false := force (fun z => s32955 h t11 z x2)
  have t13 : v a728 = true := force (fun z => s32647 h x0 t4 z)
  have t14 : v a278 = true := force (fun z => p284 h x0 z x1 t12 x2 x3 x4 x5 x6 x7)
  have t15 : v a848 = false := force (fun z => s32631 h z t13)
  exact s32644 h t14 t5 t15
theorem p291 (h : Rules v units) : v a983 = false → v a852 = false → v a468 = false → v a289 = false → v a15 = false → v a106 = false → v a221 = false → v a277 = true → v a541 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  have t0 : v a505 = false := force (fun z => p0 h z)
  have t1 : v a513 = false := force (fun z => p39 h z)
  have t2 : v a441 = true := force (fun z => s35745 h z)
  have t3 : v a485 = true := force (fun z => s35752 h z)
  have t4 : v a551 = false := force (fun z => s35750 h z)
  have t5 : v a296 = false := force (fun z => p5 h z)
  have t6 : v a535 = false := force (fun z => p18 h z)
  have t7 : v a442 = true := force (fun z => p3 h z)
  have t8 : v a197 = false := force (fun z => s35749 h z)
  have t9 : v a133 = true := force (fun z => p57 h z x8 x7)
  have t10 : v a581 = true := force (fun z => s29396 h t9 z)
  have t11 : v a941 = false := force (fun z => s29393 h t10 z)
  have t12 : v a199 = true := force (fun z => s29421 h x5 z t5 t11)
  have t13 : v a650 = true := force (fun z => s35258 h x9 z)
  have t14 : v a1010 = false := force (fun z => s35257 h t13 z)
  have t15 : v a490 = true := force (fun z => s35292 h z x8 t4 t14)
  have t16 : v a362 = false := force (fun z => s17736 h x7 z t15)
  have t17 : v a361 = false := force (fun z => s17731 h x7 z t3)
  have t18 : v a478 = true := force (fun z => s13619 h z x9 t1)
  have t19 : v a511 = false := force (fun z => s18683 h t2 t18 z)
  have t20 : v a170 = true := force (fun z => s23898 h z t19 x8 t4)
  have t21 : v a584 = true := force (fun z => s29581 h t20 z)
  have t22 : v a944 = false := force (fun z => s29574 h t21 z)
  have t23 : v a526 = true := force (fun z => s26909 h t0 z x8 t4)
  have t24 : v a484 = false := force (fun z => s18698 h t7 z t23)
  have t25 : v a369 = true := force (fun z => s26439 h z t19 x8 t4)
  have t26 : v a1 = true := force (fun z => p282 h z x9 x10)
  have t27 : v a882 = true := force (fun z => s34953 h t2 x9 z)
  have t28 : v a762 = false := force (fun z => s34945 h t27 z)
  have t29 : v a467 = true := force (fun z => s34982 h z t4 t28)
  have t30 : v a528 = true := force (fun z => s33943 h t17 t24 z x0)
  have t31 : v a486 = true := force (fun z => s33945 h t17 z t6 x0)
  have t32 : v a536 = false := force (fun z => s18708 h t7 t31 z)
  have t33 : v a286 = true := force (fun z => p290 h z t30 x1 x5 x7 x8 x9 x10)
  have t34 : v a400 = false := force (fun z => s17833 h t33 z t29)
  have t35 : v a220 = true := force (fun z => s6648 h t12 z t33)
  have t36 : v a753 = true := force (fun z => s34506 h t34 x2 z)
  have t37 : v a108 = false := force (fun z => s14584 h t26 z t35)
  have t38 : v a873 = false := force (fun z => s34488 h z t36)
  have t39 : v a407 = true := force (fun z => s29651 h t37 x6 z t22)
  have t40 : v a492 = false := force (fun z => s34513 h t39 z t38)
  have t41 : v a420 = false := force (fun z => s34527 h z t30 t38)
  have t42 : v a985 = true := force (fun z => p193 h t40 z t32 t16 t30 t29 x10)
  have t43 : v a729 = true := force (fun z => s32693 h x3 t41 z)
  have t44 : v a625 = false := force (fun z => s34127 h z t42)
  have t45 : v a849 = false := force (fun z => s32668 h z t43)
  have t46 : v a374 = false := force (fun z => s34131 h z t44)
  have t47 : v a278 = false := force (fun z => s32682 h z t25 t45)
  exact s19963 h x4 t8 t47 t46
theorem p292 (h : Rules v units) : v a468 = false → v a289 = false → v a2 = false → v a221 = false → v a277 = true → v a541 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7
  have t0 : v a296 = false := force (fun z => p5 h z)
  have t1 : v a505 = false := force (fun z => p0 h z)
  have t2 : v a442 = true := force (fun z => p3 h z)
  have t3 : v a513 = false := force (fun z => p39 h z)
  have t4 : v a441 = true := force (fun z => s35745 h z)
  have t5 : v a551 = false := force (fun z => s35750 h z)
  have t6 : v a197 = false := force (fun z => s35749 h z)
  have t7 : v a485 = true := force (fun z => s35752 h z)
  have t8 : v a882 = true := force (fun z => s34953 h t4 x6 z)
  have t9 : v a762 = false := force (fun z => s34945 h t8 z)
  have t10 : v a467 = true := force (fun z => s34982 h z t5 t9)
  have t11 : v a478 = true := force (fun z => s13619 h z x6 t3)
  have t12 : v a511 = false := force (fun z => s18683 h t4 t11 z)
  have t13 : v a79 = true := force (fun z => s21896 h z t12 x5 t5)
  have t14 : v a570 = true := force (fun z => s27294 h t13 z)
  have t15 : v a930 = false := force (fun z => s27286 h t14 z)
  have t16 : v a526 = true := force (fun z => s26909 h t1 z x5 t5)
  have t17 : v a484 = false := force (fun z => s18698 h t2 z t16)
  have t18 : v a361 = false := force (fun z => s17731 h x4 z t7)
  have t19 : v a42 = true := force (fun z => s27440 h z t18 t17 t15)
  have t20 : v a567 = true := force (fun z => s27024 h t19 z)
  have t21 : v a927 = false := force (fun z => s27020 h t20 z)
  have t22 : v a121 = true := force (fun z => s27063 h x2 z t0 t21)
  have t23 : v a300 = false := force (fun z => s16338 h t22 z t10)
  have t24 : v a1 = true := force (fun z => p282 h z x6 x7)
  have t25 : v a15 = false := force (fun z => s2 h t24 x2 z)
  have t26 : v a106 = false := force (fun z => s4 h t24 x2 z)
  have t27 : v a369 = true := force (fun z => s26439 h z t12 x5 t5)
  have t28 : v a523 = false := force (fun z => s18695 h t4 x6 z)
  have t29 : v a732 = true := force (fun z => s32984 h t23 x0 z)
  have t30 : v a852 = false := force (fun z => s32934 h z t29)
  have t31 : v a305 = false := force (fun z => s32987 h z x6 t30)
  have t32 : v a983 = true := force (fun z => p291 h z t30 x0 x1 t25 t26 x3 x4 x5 x6 x7)
  have t33 : v a623 = false := force (fun z => s33838 h z t32)
  have t34 : v a372 = false := force (fun z => s33842 h z t33)
  have t35 : v a278 = true := force (fun z => s24061 h t6 z t34 t28)
  have t36 : v a43 = true := force (fun z => s21434 h z t34 t28 x7)
  have t37 : v a849 = true := force (fun z => s32682 h t35 t27 z)
  have t38 : v a568 = true := force (fun z => s27082 h t36 z)
  have t39 : v a729 = false := force (fun z => s32668 h t37 z)
  have t40 : v a928 = false := force (fun z => s27078 h t38 z)
  have t41 : v a306 = true := force (fun z => s32703 h z t17 t39)
  have t42 : v a122 = true := force (fun z => s27136 h x2 z t31 t40)
  exact s16356 h t42 t41 t7
theorem p293 (h : Rules v units) : v a852 = false → v a372 = true → v a536 = false → v a528 = true → v a280 = true → v a15 = false → v a362 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8
  have t0 : v a513 = false := force (fun z => p39 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  have t3 : v a197 = false := force (fun z => s35749 h z)
  have t4 : v a882 = true := force (fun z => s34953 h t1 x7 z)
  have t5 : v a762 = false := force (fun z => s34945 h t4 z)
  have t6 : v a467 = true := force (fun z => s34982 h z t2 t5)
  have t7 : v a478 = true := force (fun z => s13619 h z x7 t0)
  have t8 : v a443 = true := force (fun z => s12892 h t1 z t7)
  have t9 : v a383 = false := force (fun z => s32955 h x4 z x0)
  have t10 : v a278 = false := force (fun z => s32951 h z x1 x0)
  have t11 : v a374 = true := force (fun z => s19963 h x5 t3 t10 z)
  have t12 : v a625 = true := force (fun z => s34131 h t11 z)
  have t13 : v a985 = false := force (fun z => s34127 h t12 z)
  have t14 : v a492 = true := force (fun z => p193 h z t13 x2 x6 x3 t6 x8)
  have t15 : v a548 = true := force (fun z => s34343 h t9 z x8 t13)
  exact s18720 h t8 t14 t15
theorem p294 (h : Rules v units) : v a873 = false → v a536 = false → v a528 = true → v a407 = true → v a289 = false → v a15 = false → v a362 = false → v a369 = true → v a467 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a492 = false := force (fun z => s34513 h x3 z x0)
  have t2 : v a420 = false := force (fun z => s34527 h z x2 x0)
  have t3 : v a985 = true := force (fun z => p193 h t1 z x1 x6 x2 x8 x9)
  have t4 : v a729 = true := force (fun z => s32693 h x4 t2 z)
  have t5 : v a625 = false := force (fun z => s34127 h z t3)
  have t6 : v a849 = false := force (fun z => s32668 h z t4)
  have t7 : v a374 = false := force (fun z => s34131 h z t5)
  have t8 : v a278 = false := force (fun z => s32682 h z x7 t6)
  exact s19963 h x5 t0 t8 t7
theorem p295 (h : Rules v units) : v a983 = false → v a407 = true → v a108 = false → v a289 = false → v a198 = true → v a2 = false → v a277 = true → v a541 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a532 = false := force (fun z => p10 h z)
  have t2 : v a247 = true := force (fun z => p24 h z)
  have t3 : v a516 = false := force (fun z => p16 h z)
  have t4 : v a505 = false := force (fun z => p0 h z)
  have t5 : v a513 = false := force (fun z => p39 h z)
  have t6 : v a441 = true := force (fun z => s35745 h z)
  have t7 : v a531 = false := force (fun z => p9 h z)
  have t8 : v a535 = false := force (fun z => p18 h z)
  have t9 : v a442 = true := force (fun z => p3 h z)
  have t10 : v a551 = false := force (fun z => s35750 h z)
  have t11 : v a197 = false := force (fun z => s35749 h z)
  have t12 : v a485 = true := force (fun z => s35752 h z)
  have t13 : v a478 = true := force (fun z => s13619 h z x8 t5)
  have t14 : v a511 = false := force (fun z => s18683 h t6 t13 z)
  have t15 : v a79 = true := force (fun z => s21896 h z t14 x7 t10)
  have t16 : v a570 = true := force (fun z => s27294 h t15 z)
  have t17 : v a930 = false := force (fun z => s27286 h t16 z)
  have t18 : v a526 = true := force (fun z => s26909 h t4 z x7 t10)
  have t19 : v a484 = false := force (fun z => s18698 h t9 z t18)
  have t20 : v a361 = false := force (fun z => s17731 h x6 z t12)
  have t21 : v a375 = false := force (fun z => s11309 h t20 z t19)
  have t22 : v a1 = true := force (fun z => p282 h z x8 x9)
  have t23 : v a111 = false := force (fun z => s14611 h t22 z t2)
  have t24 : v a249 = true := force (fun z => s22602 h t23 z t3 t10)
  have t25 : v a248 = true := force (fun z => s8443 h z t24 t14)
  have t26 : v a597 = true := force (fun z => s31342 h t25 z)
  have t27 : v a957 = false := force (fun z => s31336 h t26 z)
  have t28 : v a211 = true := force (fun z => s31409 h z t20 t19 t27)
  have t29 : v a107 = false := force (fun z => s14575 h t22 z t28)
  have t30 : v a119 = false := force (fun z => s3647 h t29 z t11)
  have t31 : v a3 = false := force (fun z => s107 h x5 z t30)
  have t32 : v a135 = true := force (fun z => s27385 h t31 z t21 t17)
  have t33 : v a170 = true := force (fun z => s23898 h z t14 x7 t10)
  have t34 : v a584 = true := force (fun z => s29581 h t33 z)
  have t35 : v a944 = false := force (fun z => s29574 h t34 z)
  have t36 : v a106 = false := force (fun z => s4 h t22 x5 z)
  have t37 : v a280 = true := force (fun z => s29639 h t36 t11 z t35)
  have t38 : v a15 = false := force (fun z => s2 h t22 x5 z)
  have t39 : v a650 = true := force (fun z => s35258 h x8 z)
  have t40 : v a1010 = false := force (fun z => s35257 h t39 z)
  have t41 : v a490 = true := force (fun z => s35292 h z x7 t10 t40)
  have t42 : v a362 = false := force (fun z => s17736 h x6 z t41)
  have t43 : v a369 = true := force (fun z => s26439 h z t14 x7 t10)
  have t44 : v a882 = true := force (fun z => s34953 h t6 x8 z)
  have t45 : v a762 = false := force (fun z => s34945 h t44 z)
  have t46 : v a467 = true := force (fun z => s34982 h z t10 t45)
  have t47 : v a523 = false := force (fun z => s18695 h t6 x8 z)
  have t48 : v a554 = true := force (fun z => s26922 h t0 t1 z x9)
  have t49 : v a376 = true := force (fun z => s33957 h z t7 t10 x0)
  have t50 : v a528 = true := force (fun z => s33943 h t20 t19 z x0)
  have t51 : v a486 = true := force (fun z => s33945 h t20 z t8 x0)
  have t52 : v a825 = true := force (fun z => s29744 h t32 t49 z)
  have t53 : v a536 = false := force (fun z => s18708 h t9 t51 z)
  have t54 : v a705 = false := force (fun z => s29695 h t52 z)
  have t55 : v a225 = true := force (fun z => s29711 h x2 z t54)
  have t56 : v a432 = false := force (fun z => s17425 h t55 z t48)
  have t57 : v a873 = true := force (fun z => p294 h z t53 t50 x1 x3 t38 t42 t43 t46 x9)
  have t58 : v a753 = false := force (fun z => s34488 h t57 z)
  have t59 : v a431 = true := force (fun z => s34538 h z t10 t58)
  have t60 : v a291 = false := force (fun z => s17017 h x4 z t59)
  have t61 : v a732 = true := force (fun z => s32972 h t60 t56 z)
  have t62 : v a852 = false := force (fun z => s32934 h z t61)
  have t63 : v a305 = false := force (fun z => s32987 h z x8 t62)
  have t64 : v a372 = false := force (fun z => p293 h t62 z t53 t50 t37 t38 t42 x8 x9)
  have t65 : v a278 = true := force (fun z => s24061 h t11 z t64 t47)
  have t66 : v a43 = true := force (fun z => s21434 h z t64 t47 x9)
  have t67 : v a849 = true := force (fun z => s32682 h t65 t43 z)
  have t68 : v a568 = true := force (fun z => s27082 h t66 z)
  have t69 : v a729 = false := force (fun z => s32668 h t67 z)
  have t70 : v a928 = false := force (fun z => s27078 h t68 z)
  have t71 : v a306 = true := force (fun z => s32703 h z t19 t69)
  have t72 : v a122 = true := force (fun z => s27136 h x5 z t63 t70)
  exact s16356 h t72 t71 t12
theorem p296 (h : Rules v units) : v a406 = true → v a277 = true → v a541 = false → v a421 = true → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a532 = false := force (fun z => p10 h z)
  have t2 : v a247 = true := force (fun z => p24 h z)
  have t3 : v a516 = false := force (fun z => p16 h z)
  have t4 : v a505 = false := force (fun z => p0 h z)
  have t5 : v a442 = true := force (fun z => p3 h z)
  have t6 : v a513 = false := force (fun z => p39 h z)
  have t7 : v a441 = true := force (fun z => s35745 h z)
  have t8 : v a551 = false := force (fun z => s35750 h z)
  have t9 : v a485 = true := force (fun z => s35752 h z)
  have t10 : v a296 = false := force (fun z => p5 h z)
  have t11 : v a197 = false := force (fun z => s35749 h z)
  have t12 : v a368 = true := force (fun z => p26 h z)
  have t13 : v a478 = true := force (fun z => s13619 h z x4 t6)
  have t14 : v a511 = false := force (fun z => s18683 h t7 t13 z)
  have t15 : v a79 = true := force (fun z => s21896 h z t14 x2 t8)
  have t16 : v a570 = true := force (fun z => s27294 h t15 z)
  have t17 : v a930 = false := force (fun z => s27286 h t16 z)
  have t18 : v a526 = true := force (fun z => s26909 h t4 z x2 t8)
  have t19 : v a484 = false := force (fun z => s18698 h t5 z t18)
  have t20 : v a361 = false := force (fun z => s17731 h x1 z t9)
  have t21 : v a42 = true := force (fun z => s27440 h z t20 t19 t17)
  have t22 : v a567 = true := force (fun z => s27024 h t21 z)
  have t23 : v a927 = false := force (fun z => s27020 h t22 z)
  have t24 : v a133 = true := force (fun z => p57 h z x2 x1)
  have t25 : v a581 = true := force (fun z => s29396 h t24 z)
  have t26 : v a941 = false := force (fun z => s29393 h t25 z)
  have t27 : v a1 = true := force (fun z => p282 h z x4 x5)
  have t28 : v a111 = false := force (fun z => s14611 h t27 z t2)
  have t29 : v a249 = true := force (fun z => s22602 h t28 z t3 t8)
  have t30 : v a248 = true := force (fun z => s8443 h z t29 t14)
  have t31 : v a597 = true := force (fun z => s31342 h t30 z)
  have t32 : v a957 = false := force (fun z => s31336 h t31 z)
  have t33 : v a375 = false := force (fun z => s11309 h t20 z t19)
  have t34 : v a279 = true := force (fun z => s31390 h t11 z t33 t32)
  have t35 : v a170 = true := force (fun z => s23898 h z t14 x2 t8)
  have t36 : v a584 = true := force (fun z => s29581 h t35 z)
  have t37 : v a944 = false := force (fun z => s29574 h t36 z)
  have t38 : v a369 = true := force (fun z => s26439 h z t14 x2 t8)
  have t39 : v a523 = false := force (fun z => s18695 h t7 x4 z)
  have t40 : v a554 = true := force (fun z => s26922 h t0 t1 z x5)
  have t41 : v a221 = false := force (fun z => s17356 h z x0 t9)
  have t42 : v a287 = false := force (fun z => s17851 h z x0 t9)
  have t43 : v a2 = false := force (fun z => p289 h z x0 x1 x2 x3 x4 x5)
  have t44 : v a106 = false := force (fun z => s4 h t27 t43 z)
  have t45 : v a120 = true := force (fun z => s27062 h t43 z t42 t23)
  have t46 : v a198 = true := force (fun z => s29420 h t44 z t42 t26)
  have t47 : v a199 = true := force (fun z => s29421 h t44 z t10 t26)
  have t48 : v a289 = false := force (fun z => s16292 h t45 z x3)
  have t49 : v a468 = true := force (fun z => p292 h z t48 t43 t41 x1 x2 x4 x5)
  have t50 : v a400 = false := force (fun z => s18544 h z t49 t40)
  have t51 : v a286 = true := force (fun z => p200 h z t50 t34 t39)
  have t52 : v a220 = true := force (fun z => s6648 h t47 z t51)
  have t53 : v a108 = false := force (fun z => s14584 h t27 z t52)
  have t54 : v a407 = true := force (fun z => s29651 h t53 t41 z t37)
  have t55 : v a983 = true := force (fun z => p295 h z t54 t53 t48 t46 t43 x1 x2 x4 x5)
  have t56 : v a623 = false := force (fun z => s33838 h z t55)
  have t57 : v a372 = false := force (fun z => s33842 h z t56)
  have t58 : v a278 = true := force (fun z => s24061 h t11 z t57 t39)
  have t59 : v a134 = true := force (fun z => s23436 h z t57 t39 x5)
  have t60 : v a849 = true := force (fun z => s32682 h t58 t38 z)
  have t61 : v a823 = true := force (fun z => s29524 h t59 t12 z)
  have t62 : v a729 = false := force (fun z => s32668 h t60 z)
  have t63 : v a703 = false := force (fun z => s29487 h t61 z)
  have t64 : v a420 = true := force (fun z => s32693 h t48 z t62)
  have t65 : v a223 = true := force (fun z => s29501 h t53 z t63)
  exact s17397 h t65 t64 t18
theorem p297 (h : Rules v units) : v a277 = true → v a541 = false → v a275 = true → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a532 = false := force (fun z => p10 h z)
  have t1 : v a247 = true := force (fun z => p24 h z)
  have t2 : v a516 = false := force (fun z => p16 h z)
  have t3 : v a505 = false := force (fun z => p0 h z)
  have t4 : v a413 = true := force (fun z => p27 h z)
  have t5 : v a513 = false := force (fun z => p39 h z)
  have t6 : v a441 = true := force (fun z => s35745 h z)
  have t7 : v a943 = false := force (fun z => p41 h z)
  have t8 : v a535 = false := force (fun z => p18 h z)
  have t9 : v a442 = true := force (fun z => p3 h z)
  have t10 : v a551 = false := force (fun z => s35750 h z)
  have t11 : v a444 = true := force (fun z => p14 h z)
  have t12 : v a296 = false := force (fun z => p5 h z)
  have t13 : v a531 = false := force (fun z => p9 h z)
  have t14 : v a506 = false := force (fun z => p1 h z)
  have t15 : v a485 = true := force (fun z => s35752 h z)
  have t16 : v a197 = false := force (fun z => s35749 h z)
  have t17 : v a478 = true := force (fun z => s13619 h z x3 t5)
  have t18 : v a511 = false := force (fun z => s18683 h t6 t17 z)
  have t19 : v a369 = true := force (fun z => s26439 h z t18 x1 t10)
  have t20 : v a620 = true := force (fun z => s33661 h t19 z)
  have t21 : v a980 = false := force (fun z => s33657 h t20 z)
  have t22 : v a170 = true := force (fun z => s23898 h z t18 x1 t10)
  have t23 : v a584 = true := force (fun z => s29581 h t22 z)
  have t24 : v a944 = false := force (fun z => s29574 h t23 z)
  have t25 : v a523 = false := force (fun z => s18695 h t6 x3 z)
  have t26 : v a343 = false := force (fun z => s17659 h x2 z t4)
  have t27 : v a417 = true := force (fun z => s26187 h t26 z t25 x4)
  have t28 : v a633 = true := force (fun z => s34492 h t27 z)
  have t29 : v a993 = false := force (fun z => s34489 h t28 z)
  have t30 : v a426 = true := force (fun z => s34573 h z x1 t10 t29)
  have t31 : v a345 = false := force (fun z => s17672 h x2 z t30)
  have t32 : v a526 = true := force (fun z => s26909 h t3 z x1 t10)
  have t33 : v a484 = false := force (fun z => s18698 h t9 z t32)
  have t34 : v a650 = true := force (fun z => s35258 h x3 z)
  have t35 : v a1010 = false := force (fun z => s35257 h t34 z)
  have t36 : v a490 = true := force (fun z => s35292 h z x1 t10 t35)
  have t37 : v a421 = true := force (fun z => s34572 h z t13 t10 t29)
  have t38 : v a344 = false := force (fun z => s17667 h x2 z t37)
  have t39 : v a1 = true := force (fun z => p282 h z x3 x4)
  have t40 : v a111 = false := force (fun z => s14611 h t39 z t1)
  have t41 : v a249 = true := force (fun z => s22602 h t40 z t2 t10)
  have t42 : v a248 = true := force (fun z => s8443 h z t41 t18)
  have t43 : v a597 = true := force (fun z => s31342 h t42 z)
  have t44 : v a957 = false := force (fun z => s31336 h t43 z)
  have t45 : v a554 = true := force (fun z => s26922 h t14 t0 z x4)
  have t46 : v a496 = false := force (fun z => s18726 h t11 z t45)
  have t47 : v a361 = false := force (fun z => s17731 h x0 z t15)
  have t48 : v a362 = false := force (fun z => s17736 h x0 z t36)
  have t49 : v a211 = true := force (fun z => s31409 h z t47 t33 t44)
  have t50 : v a107 = false := force (fun z => s14575 h t39 z t49)
  have t51 : v a209 = true := force (fun z => s29543 h t50 z t38 t7)
  have t52 : v a406 = false := force (fun z => p296 h z x0 x1 t37 x3 x4)
  have t53 : v a342 = true := force (fun z => s33687 h z t52 t33 t21)
  have t54 : v a486 = true := force (fun z => s34560 h t52 z t8 t29)
  have t55 : v a221 = true := force (fun z => p280 h x1 t52 z t18)
  have t56 : v a528 = true := force (fun z => s34558 h t52 t33 z t29)
  have t57 : v a420 = false := force (fun z => s12269 h t52 z t33)
  have t58 : v a408 = false := force (fun z => s17654 h x2 t53 z)
  have t59 : v a834 = true := force (fun z => s31230 h t51 t53 z)
  have t60 : v a536 = false := force (fun z => s18708 h t9 t54 z)
  have t61 : v a108 = false := force (fun z => s14585 h t39 z t55)
  have t62 : v a131 = true := force (fun z => s29678 h z t38 t57 t24)
  have t63 : v a223 = true := force (fun z => s29653 h t61 z t57 t24)
  have t64 : v a495 = true := force (fun z => s34563 h t58 z t10 t29)
  have t65 : v a714 = false := force (fun z => s31218 h t59 z)
  have t66 : v a821 = true := force (fun z => s29413 h t62 t53 z)
  have t67 : v a17 = false := force (fun z => s15071 h z t63 t37)
  have t68 : v a552 = false := force (fun z => s18724 h t11 t64 z)
  have t69 : v a553 = false := force (fun z => s18725 h t11 t64 z)
  have t70 : v a199 = true := force (fun z => s31229 h z t12 t65)
  have t71 : v a701 = false := force (fun z => s29392 h t66 z)
  have t72 : v a784 = true := force (fun z => s35613 h t13 t68 z)
  have t73 : v a1019 = true := force (fun z => s35561 h t14 t13 t69 z)
  have t74 : v a106 = false := force (fun z => s14563 h t39 z t70)
  have t75 : v a200 = true := force (fun z => s29400 h t74 z t71)
  have t76 : v a904 = false := force (fun z => s35600 h z t72)
  have t77 : v a659 = false := force (fun z => s35520 h z t73)
  have t78 : v a280 = true := force (fun z => s29639 h t74 t16 z t24)
  have t79 : v a306 = false := force (fun z => s17071 h t75 z t15)
  have t80 : v a308 = false := force (fun z => s17081 h t75 z t64)
  have t81 : v a548 = false := force (fun z => s35610 h t56 z t76)
  have t82 : v a525 = false := force (fun z => s35526 h z t77)
  have t83 : v a729 = true := force (fun z => s32703 h t79 t33 z)
  have t84 : v a732 = true := force (fun z => s32994 h t80 t46 z)
  have t85 : v a849 = false := force (fun z => s32668 h z t83)
  have t86 : v a852 = false := force (fun z => s32934 h z t84)
  have t87 : v a278 = false := force (fun z => s32682 h z t19 t85)
  have t88 : v a372 = true := force (fun z => s24061 h t16 t87 z t25)
  have t89 : v a373 = true := force (fun z => s24063 h t16 t87 z t82)
  have t90 : v a15 = true := force (fun z => p293 h t86 t88 t60 t56 t78 z t48 x3 x4)
  have t91 : v a624 = true := force (fun z => s33964 h t89 z)
  have t92 : v a198 = false := force (fun z => s740 h t90 t67 z)
  have t93 : v a984 = false := force (fun z => s33960 h t91 z)
  have t94 : v a290 = true := force (fun z => s29640 h t74 t92 z t24)
  have t95 : v a428 = true := force (fun z => s34066 h t31 z t81 t93)
  exact s32969 h t94 t95 t86
theorem p298 (h : Rules v units) : v a106 = true → v a541 = false → v a275 = true → v a355 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5
  have t0 : v a532 = false := force (fun z => p10 h z)
  have t1 : v a413 = true := force (fun z => p27 h z)
  have t2 : v a505 = false := force (fun z => p0 h z)
  have t3 : v a442 = true := force (fun z => p3 h z)
  have t4 : v a516 = false := force (fun z => p16 h z)
  have t5 : v a551 = false := force (fun z => s35750 h z)
  have t6 : v a513 = false := force (fun z => p39 h z)
  have t7 : v a247 = true := force (fun z => p24 h z)
  have t8 : v a441 = true := force (fun z => s35745 h z)
  have t9 : v a956 = false := force (fun z => p42 h z)
  have t10 : v a398 = false := force (fun z => p190 h z)
  have t11 : v a485 = true := force (fun z => s35752 h z)
  have t12 : v a531 = false := force (fun z => p9 h z)
  have t13 : v a506 = false := force (fun z => p1 h z)
  have t14 : v a197 = false := force (fun z => s35749 h z)
  have t15 : v a523 = false := force (fun z => s18695 h t8 x4 z)
  have t16 : v a1 = true := force (fun z => p282 h z x4 x5)
  have t17 : v a111 = false := force (fun z => s14611 h t16 z t7)
  have t18 : v a251 = true := force (fun z => s22611 h t17 z t15 x5)
  have t19 : v a600 = true := force (fun z => s31717 h t18 z)
  have t20 : v a960 = false := force (fun z => s31711 h t19 z)
  have t21 : v a277 = false := force (fun z => p297 h z x1 x2 x4 x5)
  have t22 : v a365 = true := force (fun z => s31814 h t14 t21 z t20)
  have t23 : v a623 = true := force (fun z => s33841 h t22 z)
  have t24 : v a983 = false := force (fun z => s33838 h t23 z)
  have t25 : v a361 = true := force (fun z => s31317 h t14 t21 z t9)
  have t26 : v a861 = true := force (fun z => s33721 h t25 t11 z)
  have t27 : v a741 = false := force (fun z => s33693 h t26 z)
  have t28 : v a478 = true := force (fun z => s13619 h z x4 t6)
  have t29 : v a511 = false := force (fun z => s18683 h t8 t28 z)
  have t30 : v a249 = true := force (fun z => s22602 h t17 z t4 t5)
  have t31 : v a248 = true := force (fun z => s8443 h z t30 t29)
  have t32 : v a597 = true := force (fun z => s31342 h t31 z)
  have t33 : v a957 = false := force (fun z => s31336 h t32 z)
  have t34 : v a362 = true := force (fun z => s31388 h t14 t21 z t33)
  have t35 : v a170 = true := force (fun z => s23898 h z t29 x1 t5)
  have t36 : v a584 = true := force (fun z => s29581 h t35 z)
  have t37 : v a944 = false := force (fun z => s29574 h t36 z)
  have t38 : v a526 = true := force (fun z => s26909 h t2 z x1 t5)
  have t39 : v a484 = false := force (fun z => s18698 h t3 z t38)
  have t40 : v a343 = false := force (fun z => s17659 h x2 z t1)
  have t41 : v a417 = true := force (fun z => s26187 h t40 z t15 x5)
  have t42 : v a633 = true := force (fun z => s34492 h t41 z)
  have t43 : v a993 = false := force (fun z => s34489 h t42 z)
  have t44 : v a421 = true := force (fun z => s34572 h z t12 t5 t43)
  have t45 : v a344 = false := force (fun z => s17667 h x2 z t44)
  have t46 : v a882 = true := force (fun z => s34953 h t8 x4 z)
  have t47 : v a762 = false := force (fun z => s34945 h t46 z)
  have t48 : v a467 = true := force (fun z => s34982 h z t5 t47)
  have t49 : v a554 = true := force (fun z => s26922 h t13 t0 z x5)
  have t50 : v a198 = false := force (fun z => s14562 h t16 x0 z)
  have t51 : v a199 = false := force (fun z => s14563 h t16 x0 z)
  have t52 : v a286 = true := force (fun z => s31319 h t50 z t10 t9)
  have t53 : v a400 = false := force (fun z => s17833 h t52 z t48)
  have t54 : v a341 = true := force (fun z => s33702 h z t53 t27)
  have t55 : v a401 = false := force (fun z => s17647 h x2 t54 z)
  have t56 : v a28 = false := force (fun z => s15211 h z x2 t54)
  have t57 : v a687 = true := force (fun z => s27046 h t56 t21 z)
  have t58 : v a807 = false := force (fun z => s27019 h z t57)
  have t59 : v a110 = false := force (fun z => s27027 h t16 z t58)
  have t60 : v a240 = true := force (fun z => s29658 h t59 z t39 t37)
  have t61 : v a838 = true := force (fun z => s31477 h t60 t11 z)
  have t62 : v a718 = false := force (fun z => s31421 h t61 z)
  have t63 : v a300 = true := force (fun z => s31436 h t51 z t62)
  have t64 : v a301 = true := force (fun z => s9852 h t63 z t48)
  have t65 : v a468 = false := force (fun z => s18004 h t63 z t49)
  have t66 : v a552 = false := force (fun z => s18002 h t63 t48 z)
  have t67 : v a743 = true := force (fun z => s33870 h x3 t65 z)
  have t68 : v a784 = true := force (fun z => s35613 h t12 t66 z)
  have t69 : v a559 = true := force (fun z => s26921 h t13 t12 t66 z)
  have t70 : v a863 = false := force (fun z => s33837 h z t67)
  have t71 : v a904 = false := force (fun z => s35600 h z t68)
  have t72 : v a472 = false := force (fun z => s18009 h t64 z t69)
  have t73 : v a360 = false := force (fun z => s33873 h z x4 t70)
  have t74 : v a487 = false := force (fun z => s33875 h t25 z t70)
  have t75 : v a492 = false := force (fun z => s33877 h t34 z t70)
  have t76 : v a754 = true := force (fun z => s34595 h t55 t72 z)
  have t77 : v a483 = true := force (fun z => s24021 h t14 t21 t73 z)
  have t78 : v a874 = false := force (fun z => s34574 h z t76)
  have t79 : v a652 = true := force (fun z => s35353 h t77 z)
  have t80 : v a1012 = false := force (fun z => s35352 h t79 z)
  have t81 : v a548 = true := force (fun z => s35432 h t75 z x5 t80)
  have t82 : v a538 = true := force (fun z => s35426 h t74 z x5 t80)
  have t83 : v a528 = false := force (fun z => s35610 h z t81 t71)
  have t84 : v a423 = false := force (fun z => s34626 h z t82 t78)
  have t85 : v a420 = true := force (fun z => s33918 h t45 z t83 t24)
  have t86 : v a289 = true := force (fun z => s31823 h t50 z t84 t20)
  exact s17892 h t86 t85 t38
theorem p299 (h : Rules v units) : v a541 = false → v a275 = true → v a276 = true → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a532 = false := force (fun z => p10 h z)
  have t2 : v a513 = false := force (fun z => p39 h z)
  have t3 : v a413 = true := force (fun z => p27 h z)
  have t4 : v a441 = true := force (fun z => s35745 h z)
  have t5 : v a531 = false := force (fun z => p9 h z)
  have t6 : v a505 = false := force (fun z => p0 h z)
  have t7 : v a551 = false := force (fun z => s35750 h z)
  have t8 : v a442 = true := force (fun z => p3 h z)
  have t9 : v a956 = false := force (fun z => p42 h z)
  have t10 : v a943 = false := force (fun z => p41 h z)
  have t11 : v a477 = true := force (fun z => s35746 h z)
  have t12 : v a398 = false := force (fun z => p190 h z)
  have t13 : v a197 = false := force (fun z => s35749 h z)
  have t14 : v a485 = true := force (fun z => s35752 h z)
  have t15 : v a523 = false := force (fun z => s18695 h t4 x3 z)
  have t16 : v a343 = false := force (fun z => s17659 h x1 z t3)
  have t17 : v a417 = true := force (fun z => s26187 h t16 z t15 x4)
  have t18 : v a633 = true := force (fun z => s34492 h t17 z)
  have t19 : v a993 = false := force (fun z => s34489 h t18 z)
  have t20 : v a421 = true := force (fun z => s34572 h z t5 t7 t19)
  have t21 : v a344 = false := force (fun z => s17667 h x1 z t20)
  have t22 : v a882 = true := force (fun z => s34953 h t4 x3 z)
  have t23 : v a762 = false := force (fun z => s34945 h t22 z)
  have t24 : v a467 = true := force (fun z => s34982 h z t7 t23)
  have t25 : v a355 = false := force (fun z => s17713 h x2 z t24)
  have t26 : v a1 = true := force (fun z => p282 h z x3 x4)
  have t27 : v a478 = true := force (fun z => s13619 h z x3 t2)
  have t28 : v a511 = false := force (fun z => s18683 h t4 t27 z)
  have t29 : v a554 = true := force (fun z => s26922 h t0 t1 z x4)
  have t30 : v a526 = true := force (fun z => s26909 h t6 z x0 t7)
  have t31 : v a170 = true := force (fun z => s23898 h z t28 x0 t7)
  have t32 : v a79 = true := force (fun z => s21896 h z t28 x0 t7)
  have t33 : v a484 = false := force (fun z => s18698 h t8 z t30)
  have t34 : v a584 = true := force (fun z => s29581 h t31 z)
  have t35 : v a570 = true := force (fun z => s27294 h t32 z)
  have t36 : v a944 = false := force (fun z => s29574 h t34 z)
  have t37 : v a930 = false := force (fun z => s27286 h t35 z)
  have t38 : v a277 = false := force (fun z => p297 h z x0 x1 x3 x4)
  have t39 : v a361 = true := force (fun z => s31317 h t13 t38 z t9)
  have t40 : v a211 = false := force (fun z => s17236 h z t39 t14)
  have t41 : v a106 = false := force (fun z => p298 h z x0 x1 t25 x3 x4)
  have t42 : v a107 = false := force (fun z => s3643 h t41 z t13)
  have t43 : v a360 = true := force (fun z => s21951 h t41 t13 t38 z)
  have t44 : v a209 = true := force (fun z => s29543 h t42 z t21 t10)
  have t45 : v a110 = false := force (fun z => s3755 h t42 z t40)
  have t46 : v a859 = true := force (fun z => s33650 h t43 t11 z)
  have t47 : v a405 = true := force (fun z => s10679 h t16 t43 z)
  have t48 : v a240 = true := force (fun z => s29658 h t45 z t33 t36)
  have t49 : v a739 = false := force (fun z => s33634 h t46 z)
  have t50 : v a432 = true := force (fun z => p184 h x3 t47 t43 z x1)
  have t51 : v a838 = true := force (fun z => s31477 h t48 t14 z)
  have t52 : v a341 = true := force (fun z => s33641 h z t12 t49)
  have t53 : v a225 = false := force (fun z => s17425 h z t50 t29)
  have t54 : v a291 = false := force (fun z => s17920 h z t50 t29)
  have t55 : v a718 = false := force (fun z => s31421 h t51 z)
  have t56 : v a286 = true := force (fun z => s8848 h x2 z t52)
  have t57 : v a220 = true := force (fun z => s7086 h t44 z t52)
  have t58 : v a198 = true := force (fun z => s31434 h z t54 t55)
  have t59 : v a108 = false := force (fun z => s14584 h t26 z t57)
  have t60 : v a15 = false := force (fun z => s14936 h z t58 t56)
  have t61 : v a705 = true := force (fun z => s29711 h t59 t53 z)
  have t62 : v a927 = true := force (fun z => s27067 h t60 t13 t38 z)
  have t63 : v a825 = false := force (fun z => s29695 h z t61)
  have t64 : v a567 = false := force (fun z => s27020 h z t62)
  have t65 : v a162 = false := force (fun z => s29768 h z t14 t63)
  have t66 : v a6 = false := force (fun z => s27021 h z t64)
  exact s27394 h t66 t65 t33 t37
theorem p300 (h : Rules v units) : v a468 = false → v a983 = false → v a751 = false → v a400 = false → v a199 = false → v a361 = false → v a490 = false → v a541 = true → v a275 = true → v a355 = false → v a960 = false → v a1 = true → v a554 = true → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  have t0 : v a943 = false := force (fun z => p41 h z)
  have t1 : v a210 = true := force (fun z => s31859 h z x9 x0 x10)
  have t2 : v a341 = true := force (fun z => s33907 h z x3 x0 x1)
  have t3 : v a107 = false := force (fun z => s14574 h x11 z t1)
  have t4 : v a399 = false := force (fun z => s17645 h x8 t2 z)
  have t5 : v a211 = true := force (fun z => s29545 h t3 z x5 t0)
  have t6 : v a462 = true := force (fun z => s34407 h t4 z x2)
  have t7 : v a542 = false := force (fun z => s18791 h t6 z x12)
  have t8 : v a299 = false := force (fun z => s17991 h z t6 x7)
  have t9 : v a362 = true := force (fun z => s33946 h z x6 t7 x1)
  have t10 : v a717 = true := force (fun z => s31349 h x4 t8 z)
  have t11 : v a837 = true := force (fun z => s31360 h t5 t9 z)
  exact s31335 h t11 t10
theorem p301 (h : Rules v units) : v a362 = false → v a213 = false → v a983 = false → v a406 = true → v a106 = true → v a490 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a532 = false := force (fun z => p10 h z)
  have t2 : v a444 = true := force (fun z => p14 h z)
  have t3 : v a441 = true := force (fun z => s35745 h z)
  have t4 : v a247 = true := force (fun z => p24 h z)
  have t5 : v a516 = false := force (fun z => p16 h z)
  have t6 : v a398 = false := force (fun z => p190 h z)
  have t7 : v a956 = false := force (fun z => p42 h z)
  have t8 : v a485 = true := force (fun z => s35752 h z)
  have t9 : v a551 = false := force (fun z => s35750 h z)
  have t10 : v a557 = true := force (fun z => p19 h z)
  have t11 : v a169 = true := force (fun z => p23 h z)
  have t12 : v a871 = true := force (fun z => s34410 h x3 t8 z)
  have t13 : v a751 = false := force (fun z => s34393 h t12 z)
  have t14 : v a287 = false := force (fun z => s17851 h z x3 t8)
  have t15 : v a1 = true := force (fun z => p282 h z x6 x7)
  have t16 : v a198 = false := force (fun z => s14562 h t15 x4 z)
  have t17 : v a286 = true := force (fun z => s31319 h t16 z t6 t7)
  have t18 : v a203 = false := force (fun z => s14567 h t15 x4 z)
  have t19 : v a111 = false := force (fun z => s14611 h t15 z t4)
  have t20 : v a249 = true := force (fun z => s22602 h t19 z t5 t9)
  have t21 : v a598 = true := force (fun z => s31428 h t20 z)
  have t22 : v a958 = false := force (fun z => s31422 h t21 z)
  have t23 : v a882 = true := force (fun z => s34953 h t3 x6 z)
  have t24 : v a762 = false := force (fun z => s34945 h t23 z)
  have t25 : v a523 = false := force (fun z => s18695 h t3 x6 z)
  have t26 : v a554 = true := force (fun z => s26922 h t0 t1 z x7)
  have t27 : v a496 = false := force (fun z => s18726 h t2 z t26)
  have t28 : v a363 = false := force (fun z => s11355 h x0 z x5)
  have t29 : v a211 = true := force (fun z => s31519 h z x0 x5 t22)
  have t30 : v a542 = true := force (fun z => s33946 h x0 x5 z x2)
  have t31 : v a495 = true := force (fun z => s33948 h t28 z t9 x2)
  have t32 : v a462 = false := force (fun z => s18791 h z t30 t26)
  have t33 : v a399 = true := force (fun z => s34407 h z t32 t13)
  have t34 : v a463 = false := force (fun z => s17829 h t17 t33 z)
  have t35 : v a29 = false := force (fun z => s15269 h z t17 t33)
  have t36 : v a545 = true := force (fun z => s34980 h t34 z t24)
  have t37 : v a687 = true := force (fun z => s27048 h t35 t14 z)
  have t38 : v a327 = false := force (fun z => s18128 h z t36 t10)
  have t39 : v a807 = false := force (fun z => s27019 h z t37)
  have t40 : v a719 = true := force (fun z => s31567 h t18 t38 z)
  have t41 : v a16 = false := force (fun z => s27039 h z t29 t39)
  have t42 : v a110 = false := force (fun z => s27027 h t15 z t39)
  have t43 : v a839 = false := force (fun z => s31543 h z t40)
  have t44 : v a689 = true := force (fun z => s27190 h t41 x1 z)
  have t45 : v a242 = false := force (fun z => s31612 h z t31 t43)
  have t46 : v a809 = false := force (fun z => s27163 h z t44)
  have t47 : v a947 = true := force (fun z => s30240 h t42 t45 t27 z)
  have t48 : v a7 = false := force (fun z => s27185 h z t11 t46)
  have t49 : v a587 = false := force (fun z => s30085 h z t47)
  have t50 : v a173 = true := force (fun z => s19894 h t48 z t25 x7)
  exact s30092 h t50 t49
theorem p302 (h : Rules v units) : v a211 = true → v a838 = false → v a983 = false → v a406 = true → v a106 = true → v a541 = true → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a532 = false := force (fun z => p10 h z)
  have t2 : v a444 = true := force (fun z => p14 h z)
  have t3 : v a398 = false := force (fun z => p190 h z)
  have t4 : v a956 = false := force (fun z => p42 h z)
  have t5 : v a485 = true := force (fun z => s35752 h z)
  have t6 : v a531 = false := force (fun z => p9 h z)
  have t7 : v a513 = false := force (fun z => p39 h z)
  have t8 : v a441 = true := force (fun z => s35745 h z)
  have t9 : v a551 = false := force (fun z => s35750 h z)
  have t10 : v a557 = true := force (fun z => p19 h z)
  have t11 : v a169 = true := force (fun z => p23 h z)
  have t12 : v a478 = true := force (fun z => s13619 h z x6 t7)
  have t13 : v a443 = true := force (fun z => s12892 h t8 z t12)
  have t14 : v a490 = false := force (fun z => s18713 h t13 z x5)
  have t15 : v a376 = true := force (fun z => s33957 h z t6 t9 x2)
  have t16 : v a213 = false := force (fun z => s31453 h z t15 x1)
  have t17 : v a362 = true := force (fun z => p301 h z t16 x2 x3 x4 t14 x6 x7)
  have t18 : v a871 = true := force (fun z => s34410 h x3 t5 z)
  have t19 : v a751 = false := force (fun z => s34393 h t18 z)
  have t20 : v a287 = false := force (fun z => s17851 h z x3 t5)
  have t21 : v a1 = true := force (fun z => p282 h z x6 x7)
  have t22 : v a198 = false := force (fun z => s14562 h t21 x4 z)
  have t23 : v a286 = true := force (fun z => s31319 h t22 z t3 t4)
  have t24 : v a203 = false := force (fun z => s14567 h t21 x4 z)
  have t25 : v a199 = false := force (fun z => s14563 h t21 x4 z)
  have t26 : v a882 = true := force (fun z => s34953 h t8 x6 z)
  have t27 : v a762 = false := force (fun z => s34945 h t26 z)
  have t28 : v a523 = false := force (fun z => s18695 h t8 x6 z)
  have t29 : v a554 = true := force (fun z => s26922 h t0 t1 z x7)
  have t30 : v a496 = false := force (fun z => s18726 h t2 z t29)
  have t31 : v a363 = false := force (fun z => s31449 h x0 z x1)
  have t32 : v a837 = true := force (fun z => s31360 h x0 t17 z)
  have t33 : v a241 = true := force (fun z => s7254 h x0 z t17)
  have t34 : v a495 = true := force (fun z => s33948 h t31 z t9 x2)
  have t35 : v a717 = false := force (fun z => s31335 h t32 z)
  have t36 : v a110 = false := force (fun z => s14605 h t21 z t33)
  have t37 : v a299 = true := force (fun z => s31349 h t25 z t35)
  have t38 : v a462 = false := force (fun z => s17991 h t37 z x5)
  have t39 : v a399 = true := force (fun z => s34407 h z t38 t19)
  have t40 : v a463 = false := force (fun z => s17829 h t23 t39 z)
  have t41 : v a29 = false := force (fun z => s15269 h z t23 t39)
  have t42 : v a545 = true := force (fun z => s34980 h t40 z t27)
  have t43 : v a687 = true := force (fun z => s27048 h t41 t20 z)
  have t44 : v a327 = false := force (fun z => s18128 h z t42 t10)
  have t45 : v a807 = false := force (fun z => s27019 h z t43)
  have t46 : v a719 = true := force (fun z => s31567 h t24 t44 z)
  have t47 : v a16 = false := force (fun z => s27039 h z x0 t45)
  have t48 : v a839 = false := force (fun z => s31543 h z t46)
  have t49 : v a689 = true := force (fun z => s27190 h t47 t16 z)
  have t50 : v a242 = false := force (fun z => s31612 h z t34 t48)
  have t51 : v a809 = false := force (fun z => s27163 h z t49)
  have t52 : v a947 = true := force (fun z => s30240 h t36 t50 t30 z)
  have t53 : v a7 = false := force (fun z => s27185 h z t11 t51)
  have t54 : v a587 = false := force (fun z => s30085 h z t52)
  have t55 : v a173 = true := force (fun z => s19894 h t53 z t28 x7)
  exact s30092 h t55 t54
theorem p303 (h : Rules v units) : v a107 = true → v a751 = false → v a381 = false → v a275 = true → v a960 = false → v a1 = true → v a554 = true → False := by
  intro x0 x1 x2 x3 x4 x5 x6
  have t0 : v a956 = false := force (fun z => p42 h z)
  have t1 : v a398 = false := force (fun z => p190 h z)
  have t2 : v a209 = false := force (fun z => s14573 h x5 x0 z)
  have t3 : v a214 = false := force (fun z => s14578 h x5 x0 z)
  have t4 : v a341 = true := force (fun z => s31325 h t2 z t1 t0)
  have t5 : v a542 = true := force (fun z => s31873 h t3 x2 z x4)
  have t6 : v a399 = false := force (fun z => s17645 h x3 t4 z)
  have t7 : v a462 = false := force (fun z => s18791 h z t5 x6)
  exact s34407 h t6 t7 x1
theorem p304 (h : Rules v units) : v a106 = false → v a107 = true → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s3643 h x0 x1 t0
theorem p305 (h : Rules v units) : v a106 = false → v a119 = true → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s3645 h x0 x1 t0
theorem p306 (h : Rules v units) : v a198 = true → v a209 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s6553 h t0 x0 x1
theorem p307 (h : Rules v units) : v a198 = true → v a275 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s6555 h t0 x0 x1
theorem p308 (h : Rules v units) : v a209 = true → v a275 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s6557 h t0 x0 x1
theorem p309 (h : Rules v units) : v a199 = true → v a276 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s6563 h t0 x0 x1
theorem p310 (h : Rules v units) : v a210 = true → v a276 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s6565 h t0 x0 x1
theorem p311 (h : Rules v units) : v a200 = true → v a211 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s6569 h t0 x0 x1
theorem p312 (h : Rules v units) : v a212 = true → v a278 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s6581 h t0 x0 x1
theorem p313 (h : Rules v units) : v a213 = true → v a279 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s6589 h t0 x0 x1
theorem p314 (h : Rules v units) : v a210 = false → v a211 = true → False := by
  intro x0 x1
  have t0 : v a230 = false := force (fun z => p4 h z)
  exact s7161 h x0 x1 t0
theorem p315 (h : Rules v units) : v a232 = true → v a234 = false → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s8012 h x0 x1 t0
theorem p316 (h : Rules v units) : v a276 = false → v a277 = true → False := by
  intro x0 x1
  have t0 : v a296 = false := force (fun z => p5 h z)
  exact s8921 h x0 x1 t0
theorem p317 (h : Rules v units) : v a278 = false → v a297 = true → False := by
  intro x0 x1
  have t0 : v a352 = false := force (fun z => s35751 h z)
  exact s8935 h x0 x1 t0
theorem p318 (h : Rules v units) : v a298 = true → v a300 = false → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s9772 h x0 x1 t0
theorem p319 (h : Rules v units) : v a306 = true → v a321 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s9998 h x0 x1 t0
theorem p320 (h : Rules v units) : v a341 = false → v a342 = true → False := by
  intro x0 x1
  have t0 : v a351 = false := force (fun z => p6 h z)
  exact s10601 h x0 x1 t0
theorem p321 (h : Rules v units) : v a344 = false → v a353 = true → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s10623 h x0 x1 t0
theorem p322 (h : Rules v units) : v a353 = true → v a361 = false → False := by
  intro x0 x1
  have t0 : v a442 = true := force (fun z => p3 h z)
  exact s10976 h x0 x1 t0
theorem p323 (h : Rules v units) : v a353 = true → v a355 = false → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s11092 h x0 x1 t0
theorem p324 (h : Rules v units) : v a360 = true → v a361 = false → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s11250 h x0 x1 t0
theorem p325 (h : Rules v units) : v a361 = true → v a376 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s11318 h x0 x1 t0
theorem p326 (h : Rules v units) : v a369 = false → v a372 = true → False := by
  intro x0 x1
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s11539 h x0 x1 t0
theorem p327 (h : Rules v units) : v a372 = false → v a383 = true → False := by
  intro x0 x1
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s11543 h x0 x1 t0
theorem p328 (h : Rules v units) : v a370 = false → v a371 = true → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  exact s11563 h x0 x1 t0
theorem p329 (h : Rules v units) : v a370 = false → v a372 = true → False := by
  intro x0 x1
  have t0 : v a517 = false := force (fun z => p17 h z)
  exact s11571 h x0 x1 t0
theorem p330 (h : Rules v units) : v a420 = true → v a456 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s12045 h t0 x0 x1
theorem p331 (h : Rules v units) : v a405 = true → v a406 = false → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s12210 h x0 x1 t0
theorem p332 (h : Rules v units) : v a406 = true → v a408 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s12276 h x0 x1 t0
theorem p333 (h : Rules v units) : v a406 = true → v a421 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s12278 h x0 x1 t0
theorem p334 (h : Rules v units) : v a408 = true → v a421 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s12280 h x0 x1 t0
theorem p335 (h : Rules v units) : v a415 = false → v a421 = true → False := by
  intro x0 x1
  have t0 : v a506 = false := force (fun z => p1 h z)
  exact s12447 h x0 x1 t0
theorem p336 (h : Rules v units) : v a414 = false → v a417 = true → False := by
  intro x0 x1
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s12499 h x0 x1 t0
theorem p337 (h : Rules v units) : v a417 = false → v a428 = true → False := by
  intro x0 x1
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s12503 h x0 x1 t0
theorem p338 (h : Rules v units) : v a443 = false → v a450 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s12890 h t0 x0 x1
theorem p339 (h : Rules v units) : v a443 = false → v a478 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s12892 h t0 x0 x1
theorem p340 (h : Rules v units) : v a445 = false → v a452 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s12906 h t0 x0 x1
theorem p341 (h : Rules v units) : v a446 = false → v a481 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s12916 h t0 x0 x1
theorem p342 (h : Rules v units) : v a462 = false → v a490 = true → False := by
  intro x0 x1
  have t0 : v a444 = true := force (fun z => p14 h z)
  exact s12992 h t0 x0 x1
theorem p343 (h : Rules v units) : v a478 = false → v a511 = false → False := by
  intro x0 x1
  have t0 : v a479 = true := force (fun z => p8 h z)
  exact s13603 h x0 t0 x1
theorem p344 (h : Rules v units) : v a478 = false → v a481 = true → False := by
  intro x0 x1
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s13619 h x0 x1 t0
theorem p345 (h : Rules v units) : v a481 = false → v a492 = true → False := by
  intro x0 x1
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s13623 h x0 x1 t0
theorem p346 (h : Rules v units) : v a484 = false → v a526 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s13723 h x0 t0 x1
theorem p347 (h : Rules v units) : v a490 = false → v a526 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s13728 h t0 x0 x1
theorem p348 (h : Rules v units) : v a523 = true → v a548 = false → False := by
  intro x0 x1
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s14181 h t0 x0 x1
theorem p349 (h : Rules v units) : v a526 = true → v a541 = true → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  exact s14286 h x0 t0 x1
theorem p350 (h : Rules v units) : v a527 = true → v a541 = true → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  exact s14288 h x0 t0 x1
theorem p351 (h : Rules v units) : v a538 = true → v a554 = false → False := by
  intro x0 x1
  have t0 : v a532 = false := force (fun z => p10 h z)
  exact s14389 h t0 x0 x1
theorem p352 (h : Rules v units) : v a541 = false → v a545 = true → False := by
  intro x0 x1
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s14445 h x0 x1 t0
theorem p353 (h : Rules v units) : v a559 = false → v a560 = true → False := by
  intro x0 x1
  have t0 : v a557 = true := force (fun z => p19 h z)
  exact s14558 h t0 x0 x1
theorem p354 (h : Rules v units) : v a1 = true → v a111 = true → False := by
  intro x0 x1
  have t0 : v a247 = true := force (fun z => p24 h z)
  exact s14611 h x0 x1 t0
theorem p355 (h : Rules v units) : v a3 = true → v a134 = true → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s14732 h x0 x1 t0
theorem p356 (h : Rules v units) : v a4 = true → v a144 = true → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s14777 h x0 x1 t0
theorem p357 (h : Rules v units) : v a15 = true → v a201 = true → False := by
  intro x0 x1
  have t0 : v a313 = true := force (fun z => p25 h z)
  exact s14963 h x0 x1 t0
theorem p358 (h : Rules v units) : v a16 = true → v a212 = true → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s15018 h x0 x1 t0
theorem p359 (h : Rules v units) : v a19 = true → v a240 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s15135 h x0 x1 t0
theorem p360 (h : Rules v units) : v a30 = true → v a298 = true → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s15327 h x0 x1 t0
theorem p361 (h : Rules v units) : v a41 = true → v a353 = true → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s15492 h x0 x1 t0
theorem p362 (h : Rules v units) : v a52 = true → v a406 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s15640 h x0 x1 t0
theorem p363 (h : Rules v units) : v a106 = true → v a201 = true → False := by
  intro x0 x1
  have t0 : v a313 = true := force (fun z => p25 h z)
  exact s15964 h x0 x1 t0
theorem p364 (h : Rules v units) : v a107 = true → v a212 = true → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s16019 h x0 x1 t0
theorem p365 (h : Rules v units) : v a108 = true → v a222 = true → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s16064 h x0 x1 t0
theorem p366 (h : Rules v units) : v a109 = true → v a232 = true → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s16108 h x0 x1 t0
theorem p367 (h : Rules v units) : v a110 = true → v a239 = true → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s16128 h x0 x1 t0
theorem p368 (h : Rules v units) : v a110 = true → v a240 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s16136 h x0 x1 t0
theorem p369 (h : Rules v units) : v a119 = true → v a278 = true → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s16239 h x0 x1 t0
theorem p370 (h : Rules v units) : v a121 = true → v a298 = true → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s16328 h x0 x1 t0
theorem p371 (h : Rules v units) : v a122 = true → v a305 = true → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s16348 h x0 x1 t0
theorem p372 (h : Rules v units) : v a122 = true → v a306 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s16356 h x0 x1 t0
theorem p373 (h : Rules v units) : v a131 = true → v a343 = true → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s16449 h x0 x1 t0
theorem p374 (h : Rules v units) : v a132 = true → v a353 = true → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s16493 h x0 x1 t0
theorem p375 (h : Rules v units) : v a133 = true → v a361 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s16521 h x0 x1 t0
theorem p376 (h : Rules v units) : v a143 = true → v a406 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s16641 h x0 x1 t0
theorem p377 (h : Rules v units) : v a198 = true → v a288 = true → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s16999 h x0 x1 t0
theorem p378 (h : Rules v units) : v a199 = true → v a298 = true → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s17043 h x0 x1 t0
theorem p379 (h : Rules v units) : v a200 = true → v a305 = true → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s17063 h x0 x1 t0
theorem p380 (h : Rules v units) : v a200 = true → v a306 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s17071 h x0 x1 t0
theorem p381 (h : Rules v units) : v a209 = true → v a343 = true → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s17164 h x0 x1 t0
theorem p382 (h : Rules v units) : v a210 = true → v a353 = true → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s17208 h x0 x1 t0
theorem p383 (h : Rules v units) : v a211 = true → v a360 = true → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s17228 h x0 x1 t0
theorem p384 (h : Rules v units) : v a211 = true → v a361 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s17236 h x0 x1 t0
theorem p385 (h : Rules v units) : v a221 = true → v a406 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s17356 h x0 x1 t0
theorem p386 (h : Rules v units) : v a275 = true → v a343 = true → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s17659 h x0 x1 t0
theorem p387 (h : Rules v units) : v a276 = true → v a353 = true → False := by
  intro x0 x1
  have t0 : v a457 = true := force (fun z => p15 h z)
  exact s17703 h x0 x1 t0
theorem p388 (h : Rules v units) : v a277 = true → v a360 = true → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s17723 h x0 x1 t0
theorem p389 (h : Rules v units) : v a277 = true → v a361 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s17731 h x0 x1 t0
theorem p390 (h : Rules v units) : v a287 = true → v a406 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s17851 h x0 x1 t0
theorem p391 (h : Rules v units) : v a301 = true → v a471 = true → False := by
  intro x0 x1
  have t0 : v a557 = true := force (fun z => p19 h z)
  exact s18007 h x0 x1 t0
theorem p392 (h : Rules v units) : v a327 = true → v a545 = true → False := by
  intro x0 x1
  have t0 : v a557 = true := force (fun z => p19 h z)
  exact s18128 h x0 x1 t0
theorem p393 (h : Rules v units) : v a335 = true → v a560 = true → False := by
  intro x0 x1
  have t0 : v a557 = true := force (fun z => p19 h z)
  exact s18136 h x0 t0 x1
theorem p394 (h : Rules v units) : v a342 = true → v a406 = true → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s18181 h x0 x1 t0
theorem p395 (h : Rules v units) : v a390 = true → v a560 = true → False := by
  intro x0 x1
  have t0 : v a557 = true := force (fun z => p19 h z)
  exact s18466 h x0 t0 x1
theorem p396 (h : Rules v units) : v a435 = true → v a560 = true → False := by
  intro x0 x1
  have t0 : v a557 = true := force (fun z => p19 h z)
  exact s18676 h x0 t0 x1
theorem p397 (h : Rules v units) : v a478 = true → v a511 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s18683 h t0 x0 x1
theorem p398 (h : Rules v units) : v a478 = true → v a512 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s18684 h t0 x0 x1
theorem p399 (h : Rules v units) : v a480 = true → v a521 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s18693 h t0 x0 x1
theorem p400 (h : Rules v units) : v a481 = true → v a523 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s18695 h t0 x0 x1
theorem p401 (h : Rules v units) : v a481 = true → v a524 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s18696 h t0 x0 x1
theorem p402 (h : Rules v units) : v a482 = true → v a525 = true → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s18697 h t0 x0 x1
theorem p403 (h : Rules v units) : v a484 = true → v a526 = true → False := by
  intro x0 x1
  have t0 : v a442 = true := force (fun z => p3 h z)
  exact s18698 h t0 x0 x1
theorem p404 (h : Rules v units) : v a486 = true → v a536 = true → False := by
  intro x0 x1
  have t0 : v a442 = true := force (fun z => p3 h z)
  exact s18708 h t0 x0 x1
theorem p405 (h : Rules v units) : v a487 = true → v a538 = true → False := by
  intro x0 x1
  have t0 : v a442 = true := force (fun z => p3 h z)
  exact s18710 h t0 x0 x1
theorem p406 (h : Rules v units) : v a495 = true → v a552 = true → False := by
  intro x0 x1
  have t0 : v a444 = true := force (fun z => p14 h z)
  exact s18724 h t0 x0 x1
theorem p407 (h : Rules v units) : v a495 = true → v a553 = true → False := by
  intro x0 x1
  have t0 : v a444 = true := force (fun z => p14 h z)
  exact s18725 h t0 x0 x1
theorem p408 (h : Rules v units) : v a496 = true → v a554 = true → False := by
  intro x0 x1
  have t0 : v a444 = true := force (fun z => p14 h z)
  exact s18726 h t0 x0 x1
theorem p409 (h : Rules v units) : v a497 = true → v a556 = true → False := by
  intro x0 x1
  have t0 : v a444 = true := force (fun z => p14 h z)
  exact s18728 h t0 x0 x1
theorem p410 (h : Rules v units) : v a471 = true → v a560 = true → False := by
  intro x0 x1
  have t0 : v a557 = true := force (fun z => p19 h z)
  exact s18802 h x0 t0 x1
theorem p411 (h : Rules v units) : v a545 = true → v a560 = true → False := by
  intro x0 x1
  have t0 : v a557 = true := force (fun z => p19 h z)
  exact s18927 h x0 t0 x1
theorem p412 (h : Rules v units) : v a275 = false → v a106 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s18929 h x2 x1 t0 x0
theorem p413 (h : Rules v units) : v a106 = false → v a277 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s18931 h x2 x0 t0 x1
theorem p414 (h : Rules v units) : v a278 = false → v a106 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s18932 h x2 x1 t0 x0
theorem p415 (h : Rules v units) : v a283 = false → v a106 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s18937 h x2 x1 t0 x0
theorem p416 (h : Rules v units) : v a284 = false → v a106 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s18938 h x2 x1 t0 x0
theorem p417 (h : Rules v units) : v a210 = false → v a107 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a351 = false := force (fun z => p6 h z)
  exact s19005 h x2 x1 x0 t0
theorem p418 (h : Rules v units) : v a248 = false → v a111 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s19167 h x2 x1 x0 t0
theorem p419 (h : Rules v units) : v a369 = false → v a134 = false → v a3 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s19552 h x2 x1 x0 t0
theorem p420 (h : Rules v units) : v a371 = false → v a3 = false → v a134 = false → False := by
  intro x0 x1 x2
  have t0 : v a520 = false := force (fun z => p31 h z)
  exact s19559 h x1 x2 x0 t0
theorem p421 (h : Rules v units) : v a414 = false → v a144 = false → v a4 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s19672 h x2 x1 x0 t0
theorem p422 (h : Rules v units) : v a6 = false → v a161 = false → v a478 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s19812 h x0 x1 x2 t0
theorem p423 (h : Rules v units) : v a7 = false → v a171 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s19885 h x0 x1 t0 t1
theorem p424 (h : Rules v units) : v a350 = false → v a15 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s19939 h x1 t0 x2 x0
theorem p425 (h : Rules v units) : v a367 = false → v a15 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s19956 h x1 t0 x2 x0
theorem p426 (h : Rules v units) : v a372 = false → v a278 = false → v a15 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s19961 h x2 t0 x1 x0
theorem p427 (h : Rules v units) : v a373 = false → v a278 = false → v a15 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s19962 h x2 t0 x1 x0
theorem p428 (h : Rules v units) : v a374 = false → v a278 = false → v a15 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s19963 h x2 t0 x1 x0
theorem p429 (h : Rules v units) : v a383 = false → v a15 = false → v a280 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s19972 h x1 t0 x2 x0
theorem p430 (h : Rules v units) : v a283 = false → v a393 = false → v a15 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s19982 h x2 t0 x0 x1
theorem p431 (h : Rules v units) : v a284 = false → v a395 = false → v a15 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s19984 h x2 t0 x0 x1
theorem p432 (h : Rules v units) : v a369 = false → v a212 = false → v a16 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s20267 h x2 x1 x0 t0
theorem p433 (h : Rules v units) : v a414 = false → v a17 = false → v a222 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s20387 h x1 x2 x0 t0
theorem p434 (h : Rules v units) : v a19 = false → v a478 = false → v a239 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s20527 h x0 x2 x1 t0
theorem p435 (h : Rules v units) : v a19 = false → v a480 = false → v a239 = false → False := by
  intro x0 x1 x2
  have t0 : v a520 = false := force (fun z => p31 h z)
  exact s20534 h x0 x2 x1 t0
theorem p436 (h : Rules v units) : v a20 = false → v a249 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s20600 h x0 x1 t0 t1
theorem p437 (h : Rules v units) : v a40 = false → v a414 = false → v a343 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s21212 h x0 x2 x1 t0
theorem p438 (h : Rules v units) : v a478 = false → v a360 = false → v a42 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s21352 h x2 x1 x0 t0
theorem p439 (h : Rules v units) : v a43 = false → v a370 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s21425 h x0 x1 t0 t1
theorem p440 (h : Rules v units) : v a44 = false → v a376 = false → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s21445 h x0 x1 t0 t1
theorem p441 (h : Rules v units) : v a405 = false → v a478 = false → v a52 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s21562 h x2 x0 x1 t0
theorem p442 (h : Rules v units) : v a53 = false → v a415 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s21635 h x0 x1 t0 t1
theorem p443 (h : Rules v units) : v a54 = false → v a421 = false → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s21655 h x0 x1 t0 t1
theorem p444 (h : Rules v units) : v a70 = false → v a548 = false → v a478 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s21828 h x0 x2 t0 x1
theorem p445 (h : Rules v units) : v a70 = false → v a549 = false → v a478 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s21829 h x0 x2 t0 x1
theorem p446 (h : Rules v units) : v a79 = false → v a541 = false → v a511 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s21896 h x0 x2 x1 t0
theorem p447 (h : Rules v units) : v a342 = false → v a106 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s21933 h x1 t0 x2 x0
theorem p448 (h : Rules v units) : v a106 = false → v a343 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s21934 h x0 t0 x2 x1
theorem p449 (h : Rules v units) : v a348 = false → v a106 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s21939 h x1 t0 x2 x0
theorem p450 (h : Rules v units) : v a349 = false → v a106 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s21940 h x1 t0 x2 x0
theorem p451 (h : Rules v units) : v a106 = false → v a276 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  exact s21942 h x0 t0 x1 t1
theorem p452 (h : Rules v units) : v a106 = false → v a360 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s21951 h x0 t0 x2 x1
theorem p453 (h : Rules v units) : v a365 = false → v a106 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s21956 h x1 t0 x2 x0
theorem p454 (h : Rules v units) : v a366 = false → v a106 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s21957 h x1 t0 x2 x0
theorem p455 (h : Rules v units) : v a278 = false → v a372 = false → v a106 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s21963 h x2 t0 x0 x1
theorem p456 (h : Rules v units) : v a314 = false → v a201 = false → v a106 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s22104 h x2 x1 x0 t0
theorem p457 (h : Rules v units) : v a369 = false → v a212 = false → v a107 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s22269 h x2 x1 x0 t0
theorem p458 (h : Rules v units) : v a414 = false → v a108 = false → v a222 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s22389 h x1 x2 x0 t0
theorem p459 (h : Rules v units) : v a416 = false → v a108 = false → v a222 = false → False := by
  intro x0 x1 x2
  have t0 : v a520 = false := force (fun z => p31 h z)
  exact s22396 h x1 x2 x0 t0
theorem p460 (h : Rules v units) : v a478 = false → v a110 = false → v a239 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s22529 h x1 x2 x0 t0
theorem p461 (h : Rules v units) : v a240 = false → v a486 = false → v a110 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s22551 h x2 x0 x1 t0
theorem p462 (h : Rules v units) : v a111 = false → v a249 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s22602 h x0 x1 t0 t1
theorem p463 (h : Rules v units) : v a414 = false → v a288 = false → v a120 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s22884 h x2 x1 x0 t0
theorem p464 (h : Rules v units) : v a431 = false → v a291 = false → v a120 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s22922 h x2 x1 x0 t0
theorem p465 (h : Rules v units) : v a305 = false → v a478 = false → v a122 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s23024 h x2 x0 x1 t0
theorem p466 (h : Rules v units) : v a306 = false → v a486 = false → v a122 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s23046 h x2 x0 x1 t0
theorem p467 (h : Rules v units) : v a414 = false → v a131 = false → v a343 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s23214 h x1 x2 x0 t0
theorem p468 (h : Rules v units) : v a416 = false → v a131 = false → v a343 = false → False := by
  intro x0 x1 x2
  have t0 : v a520 = false := force (fun z => p31 h z)
  exact s23221 h x1 x2 x0 t0
theorem p469 (h : Rules v units) : v a346 = false → v a431 = false → v a131 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s23252 h x2 x0 x1 t0
theorem p470 (h : Rules v units) : v a478 = false → v a360 = false → v a133 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s23354 h x2 x1 x0 t0
theorem p471 (h : Rules v units) : v a486 = false → v a133 = false → v a361 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s23376 h x1 x2 x0 t0
theorem p472 (h : Rules v units) : v a134 = false → v a370 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s23427 h x0 x1 t0 t1
theorem p473 (h : Rules v units) : v a405 = false → v a478 = false → v a143 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s23564 h x2 x0 x1 t0
theorem p474 (h : Rules v units) : v a486 = false → v a143 = false → v a406 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s23586 h x1 x2 x0 t0
theorem p475 (h : Rules v units) : v a144 = false → v a415 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s23637 h x0 x1 t0 t1
theorem p476 (h : Rules v units) : v a548 = false → v a161 = false → v a478 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s23830 h x1 x2 t0 x0
theorem p477 (h : Rules v units) : v a549 = false → v a478 = false → v a161 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s23831 h x2 x1 t0 x0
theorem p478 (h : Rules v units) : v a170 = false → v a541 = false → v a511 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s23898 h x0 x2 x1 t0
theorem p479 (h : Rules v units) : v a275 = false → v a341 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a396 = false := force (fun z => p7 h z)
  exact s23934 h t0 x0 x1 t1
theorem p480 (h : Rules v units) : v a405 = false → v a342 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23943 h t0 x2 x1 x0
theorem p481 (h : Rules v units) : v a410 = false → v a342 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23948 h t0 x2 x1 x0
theorem p482 (h : Rules v units) : v a411 = false → v a342 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23949 h t0 x2 x1 x0
theorem p483 (h : Rules v units) : v a412 = false → v a342 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23950 h t0 x2 x1 x0
theorem p484 (h : Rules v units) : v a417 = false → v a343 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23955 h t0 x2 x1 x0
theorem p485 (h : Rules v units) : v a418 = false → v a343 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23956 h t0 x2 x1 x0
theorem p486 (h : Rules v units) : v a419 = false → v a343 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23957 h t0 x2 x1 x0
theorem p487 (h : Rules v units) : v a345 = false → v a428 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23966 h t0 x2 x0 x1
theorem p488 (h : Rules v units) : v a348 = false → v a438 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23976 h t0 x2 x0 x1
theorem p489 (h : Rules v units) : v a348 = false → v a439 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23977 h t0 x2 x0 x1
theorem p490 (h : Rules v units) : v a349 = false → v a440 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s23978 h t0 x2 x0 x1
theorem p491 (h : Rules v units) : v a360 = false → v a481 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s24019 h t0 x2 x0 x1
end W386H1FT
