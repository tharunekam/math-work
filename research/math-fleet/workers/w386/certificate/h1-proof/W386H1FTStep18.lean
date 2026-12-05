import W386H1FTStep17
namespace W386H1FT
open W386Endpoint W40Rules W40Coloring W40Atoms
variable {v : Atom → Bool}
theorem p1065 (h : Rules v units) : v a15 = true → v a538 = false → v a199 = true → v a342 = true → v a417 = true → v a307 = true → v a421 = true → v a289 = true → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7
  have t0 : v a276 = true := force (fun z => p1018 h z)
  have t1 : v a471 = false := force (fun z => p857 h z)
  have t2 : v a106 = false := force (fun z => p1015 h z)
  have t3 : v a200 = false := force (fun z => s14957 h x0 z x5)
  have t4 : v a301 = false := force (fun z => s14951 h x0 x2 z)
  have t5 : v a701 = true := force (fun z => s29400 h t2 t3 z)
  have t6 : v a732 = true := force (fun z => s32986 h t4 t1 z)
  have t7 : v a356 = false := force (fun z => s8966 h t0 t4 z)
  have t8 : v a821 = false := force (fun z => s29392 h z t5)
  have t9 : v a852 = false := force (fun z => s32934 h z t6)
  have t10 : v a743 = true := force (fun z => s33872 h t7 t1 z)
  have t11 : v a131 = false := force (fun z => s29413 h z x3 t8)
  have t12 : v a423 = false := force (fun z => s32967 h x7 z t9)
  have t13 : v a863 = false := force (fun z => s33837 h z t10)
  have t14 : v a344 = true := force (fun z => s23239 h t11 z t12 x1)
  have t15 : v a343 = false := force (fun z => s33851 h z x4 t13)
  have t16 : v a275 = false := force (fun z => s17667 h z t14 x6)
  exact p448 h t2 t15 t16
theorem p1066 (h : Rules v units) : v a372 = false → v a417 = true → v a421 = true → v a481 = true → False := by
  intro x0 x1 x2 x3
  have t0 : v a560 = true := force (fun z => p851 h z)
  have t1 : v a545 = false := force (fun z => p858 h z)
  have t2 : v a106 = false := force (fun z => p1015 h z)
  have t3 : v a633 = true := force (fun z => s34492 h x1 z)
  have t4 : v a993 = false := force (fun z => s34489 h t3 z)
  have t5 : v a478 = true := force (fun z => p344 h z x3)
  have t6 : v a443 = true := force (fun z => p339 h z t5)
  have t7 : v a511 = false := force (fun z => p397 h t5 z)
  have t8 : v a541 = true := force (fun z => p1043 h z t7)
  have t9 : v a490 = false := force (fun z => s18713 h t6 z t8)
  have t10 : v a198 = false := force (fun z => p1055 h z x3)
  have t11 : v a289 = true := force (fun z => p585 h z t10 t2)
  have t12 : v a850 = true := force (fun z => s32753 h t11 x2 z)
  have t13 : v a730 = false := force (fun z => s32726 h t12 z)
  have t14 : v a307 = true := force (fun z => s32770 h z t9 t13)
  have t15 : v a1 = true := force (fun z => p1050 h z t9)
  have t16 : v a882 = true := force (fun z => p671 h x3 z)
  have t17 : v a762 = false := force (fun z => s34945 h t16 z)
  have t18 : v a463 = true := force (fun z => s34980 h z t1 t17)
  have t19 : v a360 = false := force (fun z => s11286 h z x0 x3)
  have t20 : v a277 = true := force (fun z => p452 h t2 t19 z)
  have t21 : v a342 = true := force (fun z => p1064 h z x0 x1 x2 x3)
  have t22 : v a199 = true := force (fun z => p1058 h z t21 x2 x3)
  have t23 : v a299 = false := force (fun z => s17049 h t22 z t18)
  have t24 : v a462 = true := force (fun z => s32764 h t23 z t13)
  have t25 : v a553 = false := force (fun z => s18790 h t24 t8 z)
  have t26 : v a233 = false := force (fun z => s17496 h z t24 t8)
  have t27 : v a785 = true := force (fun z => p685 h t25 z)
  have t28 : v a905 = false := force (fun z => s35622 h z t27)
  have t29 : v a538 = false := force (fun z => s35647 h z t0 t28)
  have t30 : v a15 = false := force (fun z => p1065 h z t29 t22 t21 x1 t14 x2 t11)
  have t31 : v a407 = false := force (fun z => p1060 h z t26 t30 t21 x1 t15)
  have t32 : v a491 = true := force (fun z => s34562 h t31 z t1 t4)
  have t33 : v a362 = false := force (fun z => s17737 h t20 z t32)
  have t34 : v a200 = false := force (fun z => s17077 h z t14 t32)
  have t35 : v a701 = true := force (fun z => s29400 h t2 t34 z)
  have t36 : v a687 = true := force (fun z => s27038 h t30 t34 z)
  have t37 : v a821 = false := force (fun z => s29392 h z t35)
  have t38 : v a807 = false := force (fun z => s27019 h z t36)
  have t39 : v a131 = false := force (fun z => s29413 h z t21 t37)
  have t40 : v a40 = false := force (fun z => s27051 h z t21 t38)
  exact p1059 h t33 t40 t39 t38 x2 t9
theorem p1067 (h : Rules v units) : v a342 = false → v a278 = false → v a372 = true → v a730 = false → v a481 = true → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a560 = true := force (fun z => p851 h z)
  have t1 : v a405 = false := force (fun z => p1041 h z)
  have t2 : v a406 = false := force (fun z => p1040 h z)
  have t3 : v a471 = false := force (fun z => p857 h z)
  have t4 : v a106 = false := force (fun z => p1015 h z)
  have t5 : v a623 = true := force (fun z => s33842 h x2 z)
  have t6 : v a983 = false := force (fun z => s33838 h t5 z)
  have t7 : v a478 = true := force (fun z => p344 h z x4)
  have t8 : v a443 = true := force (fun z => p339 h z t7)
  have t9 : v a511 = false := force (fun z => p397 h t7 z)
  have t10 : v a541 = true := force (fun z => p1043 h z t9)
  have t11 : v a490 = false := force (fun z => s18713 h t8 z t10)
  have t12 : v a307 = true := force (fun z => s32770 h z t11 x3)
  have t13 : v a198 = false := force (fun z => p1055 h z x4)
  have t14 : v a287 = true := force (fun z => s21996 h t4 t13 z t1)
  have t15 : v a446 = true := force (fun z => p341 h z x4)
  have t16 : v a502 = false := force (fun z => s18732 h t15 z t0)
  have t17 : v a361 = false := force (fun z => s10685 h x0 z t2)
  have t18 : v a301 = false := force (fun z => p1057 h x0 t17 z x2 x3 x4)
  have t19 : v a487 = true := force (fun z => s33910 h x0 t2 z t6)
  have t20 : v a732 = true := force (fun z => s32986 h t18 t3 z)
  have t21 : v a852 = false := force (fun z => s32934 h z t20)
  have t22 : v a410 = false := force (fun z => s32963 h t14 z t21)
  have t23 : v a306 = false := force (fun z => s32989 h z t19 t21)
  have t24 : v a984 = true := force (fun z => s34054 h x0 t22 t16 z)
  have t25 : v a200 = true := force (fun z => p587 h t23 t4 z)
  have t26 : v a624 = false := force (fun z => s33960 h z t24)
  have t27 : v a15 = false := force (fun z => s14957 h z t25 t12)
  have t28 : v a373 = false := force (fun z => s33964 h z t26)
  exact p427 h t28 x1 t27
theorem p1068 (h : Rules v units) : v a417 = true → v a421 = true → v a481 = true → False := by
  intro x0 x1 x2
  have t0 : v a560 = true := force (fun z => p851 h z)
  have t1 : v a545 = false := force (fun z => p858 h z)
  have t2 : v a106 = false := force (fun z => p1015 h z)
  have t3 : v a478 = true := force (fun z => p344 h z x2)
  have t4 : v a443 = true := force (fun z => p339 h z t3)
  have t5 : v a511 = false := force (fun z => p397 h t3 z)
  have t6 : v a541 = true := force (fun z => p1043 h z t5)
  have t7 : v a490 = false := force (fun z => s18713 h t4 z t6)
  have t8 : v a198 = false := force (fun z => p1055 h z x2)
  have t9 : v a289 = true := force (fun z => p585 h z t8 t2)
  have t10 : v a850 = true := force (fun z => s32753 h t9 x1 z)
  have t11 : v a730 = false := force (fun z => s32726 h t10 z)
  have t12 : v a307 = true := force (fun z => s32770 h z t7 t11)
  have t13 : v a1 = true := force (fun z => p1050 h z t7)
  have t14 : v a882 = true := force (fun z => p671 h x2 z)
  have t15 : v a762 = false := force (fun z => s34945 h t14 z)
  have t16 : v a463 = true := force (fun z => s34980 h z t1 t15)
  have t17 : v a633 = true := force (fun z => s34492 h x0 z)
  have t18 : v a993 = false := force (fun z => s34489 h t17 z)
  have t19 : v a372 = true := force (fun z => p1066 h z x0 x1 x2)
  have t20 : v a278 = false := force (fun z => p1062 h t19 z x0 x1 x2)
  have t21 : v a342 = true := force (fun z => p1067 h z t20 t19 t11 x2)
  have t22 : v a199 = true := force (fun z => p1058 h z t21 x1 x2)
  have t23 : v a299 = false := force (fun z => s17049 h t22 z t16)
  have t24 : v a462 = true := force (fun z => s32764 h t23 z t11)
  have t25 : v a553 = false := force (fun z => s18790 h t24 t6 z)
  have t26 : v a233 = false := force (fun z => s17496 h z t24 t6)
  have t27 : v a785 = true := force (fun z => p685 h t25 z)
  have t28 : v a905 = false := force (fun z => s35622 h z t27)
  have t29 : v a538 = false := force (fun z => s35647 h z t0 t28)
  have t30 : v a15 = false := force (fun z => p1065 h z t29 t22 t21 x0 t12 x1 t9)
  have t31 : v a407 = false := force (fun z => p1060 h z t26 t30 t21 x0 t13)
  have t32 : v a928 = true := force (fun z => p550 h z t20 t30)
  have t33 : v a491 = true := force (fun z => s34562 h t31 z t1 t18)
  have t34 : v a568 = false := force (fun z => s27078 h z t32)
  have t35 : v a200 = false := force (fun z => s17077 h z t12 t33)
  have t36 : v a7 = false := force (fun z => s27079 h z t34)
  have t37 : v a701 = true := force (fun z => s29400 h t2 t35 z)
  have t38 : v a687 = true := force (fun z => s27038 h t30 t35 z)
  have t39 : v a171 = true := force (fun z => p423 h t36 z)
  have t40 : v a821 = false := force (fun z => s29392 h z t37)
  have t41 : v a807 = false := force (fun z => s27019 h z t38)
  have t42 : v a585 = true := force (fun z => s29703 h t39 z)
  have t43 : v a131 = false := force (fun z => s29413 h z t21 t40)
  have t44 : v a40 = false := force (fun z => s27051 h z t21 t41)
  have t45 : v a945 = false := force (fun z => s29696 h t42 z)
  have t46 : v a362 = true := force (fun z => p1059 h z t44 t43 t41 x1 t7)
  have t47 : v a143 = true := force (fun z => s29848 h z t31 t7 t45)
  have t48 : v a277 = false := force (fun z => s17737 h z t46 t33)
  have t49 : v a581 = true := force (fun z => s29397 h t47 z)
  have t50 : v a941 = true := force (fun z => p575 h z t2 t48)
  exact s29393 h t49 t50
theorem p1069 (h : Rules v units) : v a342 = false → v a421 = true → v a481 = true → False := by
  intro x0 x1 x2
  have t0 : v a545 = false := force (fun z => p858 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a106 = false := force (fun z => p1015 h z)
  have t3 : v a560 = true := force (fun z => p851 h z)
  have t4 : v a406 = false := force (fun z => p1040 h z)
  have t5 : v a471 = false := force (fun z => p857 h z)
  have t6 : v a478 = true := force (fun z => p344 h z x2)
  have t7 : v a443 = true := force (fun z => p339 h z t6)
  have t8 : v a511 = false := force (fun z => p397 h t6 z)
  have t9 : v a541 = true := force (fun z => p1043 h z t8)
  have t10 : v a490 = false := force (fun z => s18713 h t7 z t9)
  have t11 : v a1 = true := force (fun z => p1050 h z t10)
  have t12 : v a415 = true := force (fun z => p335 h z x1)
  have t13 : v a108 = false := force (fun z => p1048 h z x2)
  have t14 : v a417 = false := force (fun z => p1068 h z x1 x2)
  have t15 : v a222 = true := force (fun z => s22399 h t13 z t14 t1)
  have t16 : v a838 = true := force (fun z => s31461 h t15 t12 z)
  have t17 : v a718 = false := force (fun z => s31421 h t16 z)
  have t18 : v a241 = true := force (fun z => s31480 h z t10 t17)
  have t19 : v a110 = false := force (fun z => s14605 h t11 z t18)
  have t20 : v a198 = false := force (fun z => p1055 h z x2)
  have t21 : v a289 = true := force (fun z => p585 h z t20 t2)
  have t22 : v a850 = true := force (fun z => s32753 h t21 x1 z)
  have t23 : v a730 = false := force (fun z => s32726 h t22 z)
  have t24 : v a526 = false := force (fun z => p349 h z t9)
  have t25 : v a456 = true := force (fun z => p670 h z t24)
  have t26 : v a882 = true := force (fun z => p671 h x2 z)
  have t27 : v a762 = false := force (fun z => s34945 h t26 z)
  have t28 : v a463 = true := force (fun z => s34980 h z t0 t27)
  have t29 : v a275 = true := force (fun z => p447 h x0 t2 z)
  have t30 : v a131 = true := force (fun z => p596 h x0 t4 z)
  have t31 : v a361 = false := force (fun z => s10685 h x0 z t4)
  have t32 : v a343 = false := force (fun z => p386 h t29 z)
  have t33 : v a372 = false := force (fun z => s10773 h t32 z t14)
  have t34 : v a15 = false := force (fun z => p1063 h z x0 t33 x1 x2)
  have t35 : v a685 = true := force (fun z => s26973 h t34 t20 z)
  have t36 : v a805 = false := force (fun z => s26960 h z t35)
  have t37 : v a3 = false := force (fun z => s26970 h z t30 t36)
  have t38 : v a133 = true := force (fun z => p564 h z t37 t31)
  have t39 : v a134 = true := force (fun z => s19562 h t37 z t33 t1)
  have t40 : v a581 = true := force (fun z => s29396 h t38 z)
  have t41 : v a823 = true := force (fun z => p580 h t39 z)
  have t42 : v a941 = false := force (fun z => s29393 h t40 z)
  have t43 : v a703 = false := force (fun z => s29487 h t41 z)
  have t44 : v a199 = true := force (fun z => p576 h z t2 t42)
  have t45 : v a240 = true := force (fun z => s29505 h t19 z t43)
  have t46 : v a299 = false := force (fun z => s17049 h t44 z t28)
  have t47 : v a462 = true := force (fun z => s32764 h t46 z t23)
  have t48 : v a553 = false := force (fun z => s18790 h t47 t9 z)
  have t49 : v a233 = false := force (fun z => s17496 h z t47 t9)
  have t50 : v a785 = true := force (fun z => p685 h t48 z)
  have t51 : v a232 = false := force (fun z => s8004 h z t49 t25)
  have t52 : v a905 = false := force (fun z => s35622 h z t50)
  have t53 : v a109 = true := force (fun z => s29503 h z t51 t43)
  have t54 : v a538 = false := force (fun z => s35647 h z t3 t52)
  have t55 : v a235 = false := force (fun z => s14599 h t11 t53 z)
  have t56 : v a487 = true := force (fun z => s26130 h x0 t4 z t54)
  have t57 : v a720 = true := force (fun z => s31781 h t55 t5 z)
  have t58 : v a840 = true := force (fun z => s31784 h t45 t56 z)
  exact s31710 h t58 t57
theorem p1070 (h : Rules v units) : v a15 = true → v a421 = true → v a481 = true → False := by
  intro x0 x1 x2
  have t0 : v a545 = false := force (fun z => p858 h z)
  have t1 : v a560 = true := force (fun z => p851 h z)
  have t2 : v a276 = true := force (fun z => p1018 h z)
  have t3 : v a471 = false := force (fun z => p857 h z)
  have t4 : v a523 = false := force (fun z => p852 h z)
  have t5 : v a106 = false := force (fun z => p1015 h z)
  have t6 : v a478 = true := force (fun z => p344 h z x2)
  have t7 : v a511 = false := force (fun z => p397 h t6 z)
  have t8 : v a541 = true := force (fun z => p1043 h z t7)
  have t9 : v a198 = false := force (fun z => p1055 h z x2)
  have t10 : v a289 = true := force (fun z => p585 h z t9 t5)
  have t11 : v a850 = true := force (fun z => s32753 h t10 x1 z)
  have t12 : v a730 = false := force (fun z => s32726 h t11 z)
  have t13 : v a882 = true := force (fun z => p671 h x2 z)
  have t14 : v a762 = false := force (fun z => s34945 h t13 z)
  have t15 : v a463 = true := force (fun z => s34980 h z t0 t14)
  have t16 : v a342 = true := force (fun z => p1069 h z x1 x2)
  have t17 : v a199 = true := force (fun z => p1058 h z t16 x1 x2)
  have t18 : v a299 = false := force (fun z => s17049 h t17 z t15)
  have t19 : v a462 = true := force (fun z => s32764 h t18 z t12)
  have t20 : v a553 = false := force (fun z => s18790 h t19 t8 z)
  have t21 : v a785 = true := force (fun z => p685 h t20 z)
  have t22 : v a905 = false := force (fun z => s35622 h z t21)
  have t23 : v a538 = false := force (fun z => s35647 h z t1 t22)
  have t24 : v a417 = false := force (fun z => p1068 h z x1 x2)
  have t25 : v a443 = true := force (fun z => p339 h z t6)
  have t26 : v a490 = false := force (fun z => s18713 h t25 z t8)
  have t27 : v a307 = true := force (fun z => s32770 h z t26 t12)
  have t28 : v a200 = false := force (fun z => s14957 h x0 z t27)
  have t29 : v a301 = false := force (fun z => s14951 h x0 t17 z)
  have t30 : v a701 = true := force (fun z => s29400 h t5 t28 z)
  have t31 : v a306 = true := force (fun z => p587 h z t5 t28)
  have t32 : v a732 = true := force (fun z => s32986 h t29 t3 z)
  have t33 : v a356 = false := force (fun z => s8966 h t2 t29 z)
  have t34 : v a821 = false := force (fun z => s29392 h z t30)
  have t35 : v a852 = false := force (fun z => s32934 h z t32)
  have t36 : v a743 = true := force (fun z => s33872 h t33 t3 z)
  have t37 : v a131 = false := force (fun z => s29413 h z t16 t34)
  have t38 : v a487 = false := force (fun z => s32989 h t31 z t35)
  have t39 : v a863 = false := force (fun z => s33837 h z t36)
  have t40 : v a343 = true := force (fun z => s23224 h t37 z t24 t4)
  have t41 : v a360 = false := force (fun z => s33873 h z x2 t39)
  have t42 : v a275 = false := force (fun z => p386 h z t40)
  have t43 : v a277 = true := force (fun z => p452 h t5 t41 z)
  have t44 : v a349 = true := force (fun z => p450 h z t5 t42)
  have t45 : v a361 = false := force (fun z => p389 h t43 z)
  have t46 : v a624 = true := force (fun z => s33961 h t44 z)
  have t47 : v a984 = true := force (fun z => s34099 h t45 t38 t23 z)
  exact s33960 h t46 t47
theorem p1071 (h : Rules v units) : v a275 = false → v a15 = false → v a538 = false → v a232 = false → v a110 = false → v a417 = false → v a1 = true → False := by
  intro x0 x1 x2 x3 x4 x5 x6
  have t0 : v a406 = false := force (fun z => p1040 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a106 = false := force (fun z => p1015 h z)
  have t3 : v a471 = false := force (fun z => p857 h z)
  have t4 : v a349 = true := force (fun z => p450 h z t2 x0)
  have t5 : v a925 = true := force (fun z => p543 h z x1 x0)
  have t6 : v a624 = true := force (fun z => s33961 h t4 z)
  have t7 : v a565 = false := force (fun z => s26961 h z t5)
  have t8 : v a984 = false := force (fun z => s33960 h t6 z)
  have t9 : v a4 = false := force (fun z => s26962 h z t7)
  have t10 : v a143 = true := force (fun z => p565 h z t9 t0)
  have t11 : v a144 = true := force (fun z => s19682 h t9 z x5 t1)
  have t12 : v a581 = true := force (fun z => s29397 h t10 z)
  have t13 : v a823 = true := force (fun z => p582 h t11 z)
  have t14 : v a941 = false := force (fun z => s29393 h t12 z)
  have t15 : v a703 = false := force (fun z => s29487 h t13 z)
  have t16 : v a277 = true := force (fun z => p575 h t14 t2 z)
  have t17 : v a240 = true := force (fun z => s29505 h x4 z t15)
  have t18 : v a109 = true := force (fun z => s29503 h z x3 t15)
  have t19 : v a361 = false := force (fun z => p389 h t16 z)
  have t20 : v a235 = false := force (fun z => s14599 h x6 t18 z)
  have t21 : v a487 = true := force (fun z => s34099 h t19 z x2 t8)
  have t22 : v a720 = true := force (fun z => s31781 h t20 t3 z)
  have t23 : v a840 = true := force (fun z => s31784 h t17 t21 z)
  exact s31710 h t23 t22
theorem p1072 (h : Rules v units) : v a421 = true → v a481 = true → False := by
  intro x0 x1
  have t0 : v a545 = false := force (fun z => p858 h z)
  have t1 : v a560 = true := force (fun z => p851 h z)
  have t2 : v a523 = false := force (fun z => p852 h z)
  have t3 : v a106 = false := force (fun z => p1015 h z)
  have t4 : v a471 = false := force (fun z => p857 h z)
  have t5 : v a198 = false := force (fun z => p1055 h z x1)
  have t6 : v a289 = true := force (fun z => p585 h z t5 t3)
  have t7 : v a478 = true := force (fun z => p344 h z x1)
  have t8 : v a443 = true := force (fun z => p339 h z t7)
  have t9 : v a511 = false := force (fun z => p397 h t7 z)
  have t10 : v a541 = true := force (fun z => p1043 h z t9)
  have t11 : v a490 = false := force (fun z => s18713 h t8 z t10)
  have t12 : v a1 = true := force (fun z => p1050 h z t11)
  have t13 : v a108 = false := force (fun z => p1048 h z x1)
  have t14 : v a526 = false := force (fun z => p349 h z t10)
  have t15 : v a456 = true := force (fun z => p670 h z t14)
  have t16 : v a882 = true := force (fun z => p671 h x1 z)
  have t17 : v a762 = false := force (fun z => s34945 h t16 z)
  have t18 : v a463 = true := force (fun z => s34980 h z t0 t17)
  have t19 : v a415 = true := force (fun z => p335 h z x0)
  have t20 : v a850 = true := force (fun z => s32753 h t6 x0 z)
  have t21 : v a730 = false := force (fun z => s32726 h t20 z)
  have t22 : v a417 = false := force (fun z => p1068 h z x0 x1)
  have t23 : v a222 = true := force (fun z => s22399 h t13 z t22 t2)
  have t24 : v a838 = true := force (fun z => s31461 h t23 t19 z)
  have t25 : v a718 = false := force (fun z => s31421 h t24 z)
  have t26 : v a241 = true := force (fun z => s31480 h z t11 t25)
  have t27 : v a110 = false := force (fun z => s14605 h t12 z t26)
  have t28 : v a342 = true := force (fun z => p1069 h z x0 x1)
  have t29 : v a199 = true := force (fun z => p1058 h z t28 x0 x1)
  have t30 : v a299 = false := force (fun z => s17049 h t29 z t18)
  have t31 : v a462 = true := force (fun z => s32764 h t30 z t21)
  have t32 : v a553 = false := force (fun z => s18790 h t31 t10 z)
  have t33 : v a233 = false := force (fun z => s17496 h z t31 t10)
  have t34 : v a785 = true := force (fun z => p685 h t32 z)
  have t35 : v a1019 = true := force (fun z => p681 h t32 z)
  have t36 : v a232 = false := force (fun z => s8004 h z t33 t15)
  have t37 : v a905 = false := force (fun z => s35622 h z t34)
  have t38 : v a659 = false := force (fun z => s35520 h z t35)
  have t39 : v a538 = false := force (fun z => s35647 h z t1 t37)
  have t40 : v a525 = false := force (fun z => s35526 h z t38)
  have t41 : v a15 = false := force (fun z => p1070 h z x0 x1)
  have t42 : v a275 = true := force (fun z => p1071 h z t41 t39 t36 t27 t22 t12)
  have t43 : v a343 = false := force (fun z => p386 h t42 z)
  have t44 : v a131 = true := force (fun z => s23224 h z t43 t22 t2)
  have t45 : v a372 = false := force (fun z => s10773 h t43 z t22)
  have t46 : v a821 = true := force (fun z => s29413 h t44 t28 z)
  have t47 : v a3 = false := force (fun z => s14706 h z t44 t28)
  have t48 : v a373 = false := force (fun z => s11619 h t45 z t2)
  have t49 : v a701 = false := force (fun z => s29392 h t46 z)
  have t50 : v a134 = true := force (fun z => s19562 h t47 z t45 t2)
  have t51 : v a395 = false := force (fun z => s11637 h t48 z t40)
  have t52 : v a109 = true := force (fun z => p571 h z t49)
  have t53 : v a200 = true := force (fun z => s29400 h t3 z t49)
  have t54 : v a823 = true := force (fun z => p580 h t50 z)
  have t55 : v a284 = true := force (fun z => p431 h z t51 t41)
  have t56 : v a235 = false := force (fun z => s14599 h t12 t52 z)
  have t57 : v a306 = false := force (fun z => p380 h t53 z)
  have t58 : v a703 = false := force (fun z => s29487 h t54 z)
  have t59 : v a613 = true := force (fun z => s33103 h t55 z)
  have t60 : v a720 = true := force (fun z => s31781 h t56 t4 z)
  have t61 : v a240 = true := force (fun z => s29505 h t27 z t58)
  have t62 : v a973 = false := force (fun z => s33102 h t59 z)
  have t63 : v a840 = false := force (fun z => s31710 h z t60)
  have t64 : v a487 = true := force (fun z => s33296 h t57 z t39 t62)
  exact s31784 h t61 t64 t63
theorem p1073 (h : Rules v units) : v a342 = false → v a344 = true → False := by
  intro x0 x1
  have t0 : v a406 = false := force (fun z => p1040 h z)
  have t1 : v a361 = false := force (fun z => s10685 h x0 z t0)
  exact s10681 h x0 x1 t1
theorem p1074 (h : Rules v units) : v a15 = true → v a481 = true → False := by
  intro x0 x1
  have t0 : v a545 = false := force (fun z => p858 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a560 = true := force (fun z => p851 h z)
  have t3 : v a276 = true := force (fun z => p1018 h z)
  have t4 : v a471 = false := force (fun z => p857 h z)
  have t5 : v a106 = false := force (fun z => p1015 h z)
  have t6 : v a421 = false := force (fun z => p1072 h z x1)
  have t7 : v a344 = true := force (fun z => p532 h z t6)
  have t8 : v a342 = true := force (fun z => p1073 h z t7)
  have t9 : v a108 = false := force (fun z => p1048 h z x1)
  have t10 : v a993 = true := force (fun z => p663 h t6 z)
  have t11 : v a633 = false := force (fun z => s34489 h z t10)
  have t12 : v a417 = false := force (fun z => s34492 h z t11)
  have t13 : v a222 = true := force (fun z => s22399 h t9 z t12 t1)
  have t14 : v a198 = false := force (fun z => p1055 h z x1)
  have t15 : v a288 = true := force (fun z => s24181 h t14 z t12 t1)
  have t16 : v a478 = true := force (fun z => p344 h z x1)
  have t17 : v a443 = true := force (fun z => p339 h z t16)
  have t18 : v a511 = false := force (fun z => p397 h t16 z)
  have t19 : v a541 = true := force (fun z => p1043 h z t18)
  have t20 : v a490 = false := force (fun z => s18713 h t17 z t19)
  have t21 : v a882 = true := force (fun z => p671 h x1 z)
  have t22 : v a762 = false := force (fun z => s34945 h t21 z)
  have t23 : v a463 = true := force (fun z => s34980 h z t0 t22)
  have t24 : v a354 = false := force (fun z => s17709 h t3 z t23)
  have t25 : v a201 = false := force (fun z => p357 h x0 z)
  have t26 : v a317 = true := force (fun z => s22114 h t5 t25 z t1)
  have t27 : v a612 = true := force (fun z => s32940 h t26 z)
  have t28 : v a972 = false := force (fun z => s32935 h t27 z)
  have t29 : v a321 = true := force (fun z => p639 h z t28)
  have t30 : v a202 = false := force (fun z => s14971 h x0 z t29)
  have t31 : v a703 = true := force (fun z => s29497 h t5 t30 z)
  have t32 : v a823 = false := force (fun z => s29487 h z t31)
  have t33 : v a144 = false := force (fun z => p582 h z t32)
  have t34 : v a415 = true := force (fun z => p475 h t33 z)
  have t35 : v a414 = true := force (fun z => s12483 h z t34 t18)
  have t36 : v a850 = true := force (fun z => s32751 h t15 t34 z)
  have t37 : v a837 = true := force (fun z => s31370 h t13 t35 z)
  have t38 : v a730 = false := force (fun z => s32726 h t36 z)
  have t39 : v a717 = false := force (fun z => s31335 h t37 z)
  have t40 : v a307 = true := force (fun z => s32770 h z t20 t38)
  have t41 : v a200 = false := force (fun z => s14957 h x0 z t40)
  have t42 : v a701 = true := force (fun z => s29400 h t5 t41 z)
  have t43 : v a306 = true := force (fun z => p587 h z t5 t41)
  have t44 : v a821 = false := force (fun z => s29392 h z t42)
  have t45 : v a131 = false := force (fun z => s29413 h z t8 t44)
  have t46 : v a343 = true := force (fun z => s23224 h t45 z t12 t1)
  have t47 : v a275 = false := force (fun z => p386 h z t46)
  have t48 : v a861 = true := force (fun z => s33705 h t46 t34 z)
  have t49 : v a349 = true := force (fun z => p450 h z t5 t47)
  have t50 : v a741 = false := force (fun z => s33693 h t48 z)
  have t51 : v a624 = true := force (fun z => s33961 h t49 z)
  have t52 : v a462 = true := force (fun z => s33718 h t24 z t50)
  have t53 : v a984 = false := force (fun z => s33960 h t51 z)
  have t54 : v a553 = false := force (fun z => s18790 h t52 t19 z)
  have t55 : v a299 = false := force (fun z => s17991 h z t52 t19)
  have t56 : v a785 = true := force (fun z => p685 h t54 z)
  have t57 : v a199 = true := force (fun z => s31349 h z t55 t39)
  have t58 : v a905 = false := force (fun z => s35622 h z t56)
  have t59 : v a301 = false := force (fun z => s14951 h x0 t57 z)
  have t60 : v a538 = false := force (fun z => s35647 h z t2 t58)
  have t61 : v a732 = true := force (fun z => s32986 h t59 t4 z)
  have t62 : v a356 = false := force (fun z => s8966 h t3 t59 z)
  have t63 : v a852 = false := force (fun z => s32934 h z t61)
  have t64 : v a743 = true := force (fun z => s33872 h t62 t4 z)
  have t65 : v a487 = false := force (fun z => s32989 h t43 z t63)
  have t66 : v a863 = false := force (fun z => s33837 h z t64)
  have t67 : v a361 = true := force (fun z => s34099 h z t65 t60 t53)
  have t68 : v a360 = false := force (fun z => s33873 h z x1 t66)
  have t69 : v a277 = false := force (fun z => p389 h z t67)
  exact p452 h t5 t68 t69
theorem p1075 (h : Rules v units) : v a372 = true → v a481 = true → False := by
  intro x0 x1
  have t0 : v a406 = false := force (fun z => p1040 h z)
  have t1 : v a545 = false := force (fun z => p858 h z)
  have t2 : v a279 = true := force (fun z => p1019 h z)
  have t3 : v a523 = false := force (fun z => p852 h z)
  have t4 : v a106 = false := force (fun z => p1015 h z)
  have t5 : v a560 = true := force (fun z => p851 h z)
  have t6 : v a882 = true := force (fun z => p671 h x1 z)
  have t7 : v a762 = false := force (fun z => s34945 h t6 z)
  have t8 : v a463 = true := force (fun z => s34980 h z t1 t7)
  have t9 : v a421 = false := force (fun z => p1072 h z x1)
  have t10 : v a54 = true := force (fun z => p443 h z t9)
  have t11 : v a52 = true := force (fun z => s2403 h z t10 t0)
  have t12 : v a567 = true := force (fun z => s27025 h t11 z)
  have t13 : v a927 = false := force (fun z => s27020 h t12 z)
  have t14 : v a15 = false := force (fun z => p1074 h z x1)
  have t15 : v a199 = true := force (fun z => p549 h t14 t13 z)
  have t16 : v a299 = false := force (fun z => s17049 h t15 z t8)
  have t17 : v a993 = true := force (fun z => p663 h t9 z)
  have t18 : v a633 = false := force (fun z => s34489 h z t17)
  have t19 : v a417 = false := force (fun z => s34492 h z t18)
  have t20 : v a478 = true := force (fun z => p344 h z x1)
  have t21 : v a443 = true := force (fun z => p339 h z t20)
  have t22 : v a511 = false := force (fun z => p397 h t20 z)
  have t23 : v a541 = true := force (fun z => p1043 h z t22)
  have t24 : v a490 = false := force (fun z => s18713 h t21 z t23)
  have t25 : v a1 = true := force (fun z => p1050 h z t24)
  have t26 : v a526 = false := force (fun z => p349 h z t23)
  have t27 : v a456 = true := force (fun z => p670 h z t26)
  have t28 : v a623 = true := force (fun z => s33842 h x0 z)
  have t29 : v a343 = true := force (fun z => s10773 h z x0 t19)
  have t30 : v a983 = false := force (fun z => s33838 h t28 z)
  have t31 : v a275 = false := force (fun z => p386 h z t29)
  have t32 : v a376 = true := force (fun z => p651 h z t30)
  have t33 : v a925 = true := force (fun z => p543 h z t14 t31)
  have t34 : v a850 = true := force (fun z => s32743 h t2 t32 z)
  have t35 : v a321 = true := force (fun z => s9126 h t2 z t32)
  have t36 : v a565 = false := force (fun z => s26961 h z t33)
  have t37 : v a730 = false := force (fun z => s32726 h t34 z)
  have t38 : v a4 = false := force (fun z => s26962 h z t36)
  have t39 : v a462 = true := force (fun z => s32764 h t16 z t37)
  have t40 : v a144 = true := force (fun z => s19682 h t38 z t19 t3)
  have t41 : v a553 = false := force (fun z => s18790 h t39 t23 z)
  have t42 : v a233 = false := force (fun z => s17496 h z t39 t23)
  have t43 : v a823 = true := force (fun z => p582 h t40 z)
  have t44 : v a785 = true := force (fun z => p685 h t41 z)
  have t45 : v a232 = false := force (fun z => s8004 h z t42 t27)
  have t46 : v a703 = false := force (fun z => s29487 h t43 z)
  have t47 : v a905 = false := force (fun z => s35622 h z t44)
  have t48 : v a202 = true := force (fun z => s29497 h t4 z t46)
  have t49 : v a538 = false := force (fun z => s35647 h z t5 t47)
  have t50 : v a838 = true := force (fun z => s31441 h t48 t35 z)
  have t51 : v a110 = true := force (fun z => p1071 h t31 t14 t49 t45 z t19 t25)
  have t52 : v a718 = false := force (fun z => s31421 h t50 z)
  have t53 : v a241 = false := force (fun z => s14605 h t25 t51 z)
  exact s31480 h t53 t24 t52
theorem p1076 (h : Rules v units) : v a200 = false → v a462 = true → v a481 = true → False := by
  intro x0 x1 x2
  have t0 : v a560 = true := force (fun z => p851 h z)
  have t1 : v a106 = false := force (fun z => p1015 h z)
  have t2 : v a523 = false := force (fun z => p852 h z)
  have t3 : v a478 = true := force (fun z => p344 h z x2)
  have t4 : v a511 = false := force (fun z => p397 h t3 z)
  have t5 : v a541 = true := force (fun z => p1043 h z t4)
  have t6 : v a553 = false := force (fun z => s18790 h x1 t5 z)
  have t7 : v a785 = true := force (fun z => p685 h t6 z)
  have t8 : v a905 = false := force (fun z => s35622 h z t7)
  have t9 : v a538 = false := force (fun z => s35647 h z t0 t8)
  have t10 : v a526 = false := force (fun z => p349 h z t5)
  have t11 : v a456 = true := force (fun z => p670 h z t10)
  have t12 : v a233 = false := force (fun z => s17496 h z x1 t5)
  have t13 : v a232 = false := force (fun z => s8004 h z t12 t11)
  have t14 : v a15 = false := force (fun z => p1074 h z x2)
  have t15 : v a421 = false := force (fun z => p1072 h z x2)
  have t16 : v a344 = true := force (fun z => p532 h z t15)
  have t17 : v a342 = true := force (fun z => p1073 h z t16)
  have t18 : v a993 = true := force (fun z => p663 h t15 z)
  have t19 : v a633 = false := force (fun z => s34489 h z t18)
  have t20 : v a417 = false := force (fun z => s34492 h z t19)
  have t21 : v a443 = true := force (fun z => p339 h z t3)
  have t22 : v a490 = false := force (fun z => s18713 h t21 z t5)
  have t23 : v a1 = true := force (fun z => p1050 h z t22)
  have t24 : v a701 = true := force (fun z => s29400 h t1 x0 z)
  have t25 : v a687 = true := force (fun z => s27038 h t14 x0 z)
  have t26 : v a821 = false := force (fun z => s29392 h z t24)
  have t27 : v a807 = false := force (fun z => s27019 h z t25)
  have t28 : v a131 = false := force (fun z => s29413 h z t17 t26)
  have t29 : v a110 = false := force (fun z => s27027 h t23 z t27)
  have t30 : v a343 = true := force (fun z => s23224 h t28 z t20 t2)
  have t31 : v a275 = true := force (fun z => p1071 h z t14 t9 t13 t29 t20 t23)
  exact p386 h t31 t30
theorem p1077 (h : Rules v units) : v a131 = true → v a487 = true → v a481 = true → False := by
  intro x0 x1 x2
  have t0 : v a523 = false := force (fun z => p852 h z)
  have t1 : v a471 = false := force (fun z => p857 h z)
  have t2 : v a372 = false := force (fun z => p1075 h z x2)
  have t3 : v a421 = false := force (fun z => p1072 h z x2)
  have t4 : v a344 = true := force (fun z => p532 h z t3)
  have t5 : v a342 = true := force (fun z => p1073 h z t4)
  have t6 : v a108 = false := force (fun z => p1048 h z x2)
  have t7 : v a993 = true := force (fun z => p663 h t3 z)
  have t8 : v a633 = false := force (fun z => s34489 h z t7)
  have t9 : v a417 = false := force (fun z => s34492 h z t8)
  have t10 : v a222 = true := force (fun z => s22399 h t6 z t9 t0)
  have t11 : v a478 = true := force (fun z => p344 h z x2)
  have t12 : v a443 = true := force (fun z => p339 h z t11)
  have t13 : v a511 = false := force (fun z => p397 h t11 z)
  have t14 : v a541 = true := force (fun z => p1043 h z t13)
  have t15 : v a490 = false := force (fun z => s18713 h t12 z t14)
  have t16 : v a1 = true := force (fun z => p1050 h z t15)
  have t17 : v a343 = false := force (fun z => p373 h x0 z)
  have t18 : v a821 = true := force (fun z => s29413 h x0 t5 z)
  have t19 : v a3 = false := force (fun z => s14706 h z x0 t5)
  have t20 : v a415 = true := force (fun z => p531 h t17 z)
  have t21 : v a701 = false := force (fun z => s29392 h t18 z)
  have t22 : v a134 = true := force (fun z => s19562 h t19 z t2 t0)
  have t23 : v a838 = true := force (fun z => s31461 h t10 t20 z)
  have t24 : v a109 = true := force (fun z => p571 h z t21)
  have t25 : v a823 = true := force (fun z => p580 h t22 z)
  have t26 : v a718 = false := force (fun z => s31421 h t23 z)
  have t27 : v a235 = false := force (fun z => s14599 h t16 t24 z)
  have t28 : v a703 = false := force (fun z => s29487 h t25 z)
  have t29 : v a241 = true := force (fun z => s31480 h z t15 t26)
  have t30 : v a720 = true := force (fun z => s31781 h t27 t1 z)
  have t31 : v a110 = false := force (fun z => s14605 h t16 z t29)
  have t32 : v a840 = false := force (fun z => s31710 h z t30)
  have t33 : v a240 = true := force (fun z => s29505 h t31 z t28)
  exact s31784 h t33 x1 t32
theorem p1078 (h : Rules v units) : v a730 = false → v a481 = true → False := by
  intro x0 x1
  have t0 : v a406 = false := force (fun z => p1040 h z)
  have t1 : v a107 = false := force (fun z => p1016 h z)
  have t2 : v a560 = true := force (fun z => p851 h z)
  have t3 : v a523 = false := force (fun z => p852 h z)
  have t4 : v a106 = false := force (fun z => p1015 h z)
  have t5 : v a545 = false := force (fun z => p858 h z)
  have t6 : v a372 = false := force (fun z => p1075 h z x1)
  have t7 : v a373 = false := force (fun z => s11619 h t6 z t3)
  have t8 : v a421 = false := force (fun z => p1072 h z x1)
  have t9 : v a54 = true := force (fun z => p443 h z t8)
  have t10 : v a52 = true := force (fun z => s2403 h z t9 t0)
  have t11 : v a567 = true := force (fun z => s27025 h t10 z)
  have t12 : v a927 = false := force (fun z => s27020 h t11 z)
  have t13 : v a15 = false := force (fun z => p1074 h z x1)
  have t14 : v a277 = true := force (fun z => p548 h t12 t13 z)
  have t15 : v a361 = false := force (fun z => p389 h t14 z)
  have t16 : v a211 = true := force (fun z => p590 h z t1 t15)
  have t17 : v a882 = true := force (fun z => p671 h x1 z)
  have t18 : v a762 = false := force (fun z => s34945 h t17 z)
  have t19 : v a463 = true := force (fun z => s34980 h z t5 t18)
  have t20 : v a199 = true := force (fun z => p549 h t13 t12 z)
  have t21 : v a299 = false := force (fun z => s17049 h t20 z t19)
  have t22 : v a993 = true := force (fun z => p663 h t8 z)
  have t23 : v a633 = false := force (fun z => s34489 h z t22)
  have t24 : v a417 = false := force (fun z => s34492 h z t23)
  have t25 : v a478 = true := force (fun z => p344 h z x1)
  have t26 : v a443 = true := force (fun z => p339 h z t25)
  have t27 : v a511 = false := force (fun z => p397 h t25 z)
  have t28 : v a541 = true := force (fun z => p1043 h z t27)
  have t29 : v a490 = false := force (fun z => s18713 h t26 z t28)
  have t30 : v a1 = true := force (fun z => p1050 h z t29)
  have t31 : v a526 = false := force (fun z => p349 h z t28)
  have t32 : v a456 = true := force (fun z => p670 h z t31)
  have t33 : v a307 = true := force (fun z => s32770 h z t29 x0)
  have t34 : v a462 = true := force (fun z => s32764 h t21 z x0)
  have t35 : v a553 = false := force (fun z => s18790 h t34 t28 z)
  have t36 : v a233 = false := force (fun z => s17496 h z t34 t28)
  have t37 : v a785 = true := force (fun z => p685 h t35 z)
  have t38 : v a1019 = true := force (fun z => p681 h t35 z)
  have t39 : v a232 = false := force (fun z => s8004 h z t36 t32)
  have t40 : v a905 = false := force (fun z => s35622 h z t37)
  have t41 : v a659 = false := force (fun z => s35520 h z t38)
  have t42 : v a538 = false := force (fun z => s35647 h z t2 t40)
  have t43 : v a525 = false := force (fun z => s35526 h z t41)
  have t44 : v a395 = false := force (fun z => s11637 h t7 z t43)
  have t45 : v a284 = true := force (fun z => p431 h z t44 t13)
  have t46 : v a613 = true := force (fun z => s33103 h t45 z)
  have t47 : v a973 = false := force (fun z => s33102 h t46 z)
  have t48 : v a200 = true := force (fun z => p1076 h z t34 x1)
  have t49 : v a306 = false := force (fun z => p380 h t48 z)
  have t50 : v a491 = false := force (fun z => s17077 h t48 t33 z)
  have t51 : v a487 = true := force (fun z => s33296 h t49 z t42 t47)
  have t52 : v a131 = false := force (fun z => p1077 h z t51 x1)
  have t53 : v a343 = true := force (fun z => s23224 h t52 z t24 t3)
  have t54 : v a275 = false := force (fun z => p386 h z t53)
  have t55 : v a348 = true := force (fun z => p449 h z t4 t54)
  have t56 : v a110 = true := force (fun z => p1071 h t54 t13 t42 t39 z t24 t30)
  have t57 : v a623 = true := force (fun z => s33839 h t55 z)
  have t58 : v a241 = false := force (fun z => s14605 h t30 t56 z)
  have t59 : v a983 = false := force (fun z => s33838 h t57 z)
  have t60 : v a362 = false := force (fun z => s7254 h t16 t58 z)
  exact s33947 h t60 t50 t5 t59
theorem p1079 (h : Rules v units) : v a850 = false → v a288 = true → False := by
  intro x0 x1
  have t0 : v a106 = false := force (fun z => p1015 h z)
  have t1 : v a279 = true := force (fun z => p1019 h z)
  have t2 : v a415 = false := force (fun z => s32751 h x1 z x0)
  have t3 : v a376 = false := force (fun z => s32743 h t1 z x0)
  have t4 : v a343 = true := force (fun z => p531 h z t2)
  have t5 : v a983 = true := force (fun z => p651 h t3 z)
  have t6 : v a275 = false := force (fun z => p386 h z t4)
  have t7 : v a623 = false := force (fun z => s33838 h z t5)
  have t8 : v a348 = true := force (fun z => p449 h z t0 t6)
  exact s33839 h t8 t7
theorem p1080 (h : Rules v units) : v a481 = true → False := by
  intro x0
  have t0 : v a523 = false := force (fun z => p852 h z)
  have t1 : v a198 = false := force (fun z => p1055 h z x0)
  have t2 : v a421 = false := force (fun z => p1072 h z x0)
  have t3 : v a993 = true := force (fun z => p663 h t2 z)
  have t4 : v a633 = false := force (fun z => s34489 h z t3)
  have t5 : v a417 = false := force (fun z => s34492 h z t4)
  have t6 : v a288 = true := force (fun z => s24181 h t1 z t5 t0)
  have t7 : v a730 = true := force (fun z => p1078 h z x0)
  have t8 : v a850 = false := force (fun z => s32726 h z t7)
  exact p1079 h t8 t6
theorem p1081 (h : Rules v units) : v a482 = true → False := by
  intro x0
  have t0 : v a481 = false := force (fun z => p1080 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  exact s13699 h t0 x0 t1
theorem p1082 (h : Rules v units) : v a143 = false → False := by
  intro x0
  have t0 : v a481 = false := force (fun z => p1080 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a405 = false := force (fun z => p1041 h z)
  exact s23574 h x0 t2 t0 t1
theorem p1083 (h : Rules v units) : v a221 = false → False := by
  intro x0
  have t0 : v a481 = false := force (fun z => p1080 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a405 = false := force (fun z => p1041 h z)
  exact s24861 h x0 t2 t0 t1
theorem p1084 (h : Rules v units) : v a342 = false → False := by
  intro x0
  have t0 : v a481 = false := force (fun z => p1080 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a405 = false := force (fun z => p1041 h z)
  exact s26115 h x0 t2 t0 t1
theorem p1085 (h : Rules v units) : v a417 = true → False := by
  intro x0
  have t0 : v a481 = false := force (fun z => p1080 h z)
  have t1 : v a405 = false := force (fun z => p1041 h z)
  exact s12245 h t1 x0 t0
theorem p1086 (h : Rules v units) : v a581 = false → False := by
  intro x0
  have t0 : v a143 = true := force (fun z => p1082 h z)
  exact s29397 h t0 x0
theorem p1087 (h : Rules v units) : v a941 = true → False := by
  intro x0
  have t0 : v a581 = true := force (fun z => p1086 h z)
  exact s29393 h t0 x0
theorem p1088 (h : Rules v units) : v a277 = false → False := by
  intro x0
  have t0 : v a941 = false := force (fun z => p1087 h z)
  have t1 : v a106 = false := force (fun z => p1015 h z)
  exact p575 h t0 t1 x0
theorem p1089 (h : Rules v units) : v a360 = true → False := by
  intro x0
  have t0 : v a277 = true := force (fun z => p1088 h z)
  exact p388 h t0 x0
theorem p1090 (h : Rules v units) : v a372 = true → False := by
  intro x0
  have t0 : v a360 = false := force (fun z => p1089 h z)
  have t1 : v a481 = false := force (fun z => p1080 h z)
  exact s11285 h t0 x0 t1
theorem p1091 (h : Rules v units) : v a984 = false → False := by
  intro x0
  have t0 : v a360 = false := force (fun z => p1089 h z)
  have t1 : v a481 = false := force (fun z => p1080 h z)
  have t2 : v a523 = false := force (fun z => p852 h z)
  exact s34095 h t0 t1 t2 x0
theorem p1092 (h : Rules v units) : v a373 = true → False := by
  intro x0
  have t0 : v a360 = false := force (fun z => p1089 h z)
  have t1 : v a482 = false := force (fun z => p1081 h z)
  exact s11293 h t0 x0 t1
theorem p1093 (h : Rules v units) : v a393 = true → False := by
  intro x0
  have t0 : v a372 = false := force (fun z => p1090 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  exact s11621 h t0 x0 t1
theorem p1094 (h : Rules v units) : v a624 = true → False := by
  intro x0
  have t0 : v a984 = true := force (fun z => p1091 h z)
  exact s33960 h x0 t0
theorem p1095 (h : Rules v units) : v a349 = true → False := by
  intro x0
  have t0 : v a624 = false := force (fun z => p1094 h z)
  exact s33961 h x0 t0
theorem p1096 (h : Rules v units) : v a275 = false → False := by
  intro x0
  have t0 : v a349 = false := force (fun z => p1095 h z)
  have t1 : v a106 = false := force (fun z => p1015 h z)
  exact p450 h t0 t1 x0
theorem p1097 (h : Rules v units) : v a343 = true → False := by
  intro x0
  have t0 : v a275 = true := force (fun z => p1096 h z)
  exact p386 h t0 x0
theorem p1098 (h : Rules v units) : v a415 = false → False := by
  intro x0
  have t0 : v a343 = false := force (fun z => p1097 h z)
  exact p531 h t0 x0
theorem p1099 (h : Rules v units) : v a131 = false → False := by
  intro x0
  have t0 : v a343 = false := force (fun z => p1097 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a417 = false := force (fun z => p1085 h z)
  exact s23224 h x0 t0 t2 t1
theorem p1100 (h : Rules v units) : v a821 = false → False := by
  intro x0
  have t0 : v a131 = true := force (fun z => p1099 h z)
  have t1 : v a342 = true := force (fun z => p1084 h z)
  exact s29413 h t0 t1 x0
theorem p1101 (h : Rules v units) : v a3 = true → False := by
  intro x0
  have t0 : v a131 = true := force (fun z => p1099 h z)
  have t1 : v a342 = true := force (fun z => p1084 h z)
  exact s14706 h x0 t0 t1
theorem p1102 (h : Rules v units) : v a701 = true → False := by
  intro x0
  have t0 : v a821 = true := force (fun z => p1100 h z)
  exact s29392 h t0 x0
theorem p1103 (h : Rules v units) : v a134 = false → False := by
  intro x0
  have t0 : v a3 = false := force (fun z => p1101 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a372 = false := force (fun z => p1090 h z)
  exact s19562 h t0 x0 t2 t1
theorem p1104 (h : Rules v units) : v a109 = false → False := by
  intro x0
  have t0 : v a701 = false := force (fun z => p1102 h z)
  exact p571 h x0 t0
theorem p1105 (h : Rules v units) : v a200 = false → False := by
  intro x0
  have t0 : v a701 = false := force (fun z => p1102 h z)
  have t1 : v a106 = false := force (fun z => p1015 h z)
  exact s29400 h t1 x0 t0
theorem p1106 (h : Rules v units) : v a823 = false → False := by
  intro x0
  have t0 : v a134 = true := force (fun z => p1103 h z)
  exact p580 h t0 x0
theorem p1107 (h : Rules v units) : v a305 = true → False := by
  intro x0
  have t0 : v a200 = true := force (fun z => p1105 h z)
  exact p379 h t0 x0
theorem p1108 (h : Rules v units) : v a703 = true → False := by
  intro x0
  have t0 : v a823 = true := force (fun z => p1106 h z)
  exact s29487 h t0 x0
theorem p1109 (h : Rules v units) : v a973 = false → False := by
  intro x0
  have t0 : v a305 = false := force (fun z => p1107 h z)
  have t1 : v a481 = false := force (fun z => p1080 h z)
  have t2 : v a523 = false := force (fun z => p852 h z)
  exact s33292 h t0 t1 t2 x0
theorem p1110 (h : Rules v units) : v a202 = false → False := by
  intro x0
  have t0 : v a703 = false := force (fun z => p1108 h z)
  have t1 : v a106 = false := force (fun z => p1015 h z)
  exact s29497 h t1 x0 t0
theorem p1111 (h : Rules v units) : v a613 = true → False := by
  intro x0
  have t0 : v a973 = true := force (fun z => p1109 h z)
  exact s33102 h x0 t0
theorem p1112 (h : Rules v units) : v a284 = true → False := by
  intro x0
  have t0 : v a613 = false := force (fun z => p1111 h z)
  exact s33103 h x0 t0
theorem p1113 (h : Rules v units) : v a1 = false → False := by
  intro x0
  have t0 : v a284 = false := force (fun z => p1112 h z)
  have t1 : v a106 = false := force (fun z => p1015 h z)
  exact p416 h t0 t1 x0
theorem p1114 (h : Rules v units) : v a108 = true → False := by
  intro x0
  have t0 : v a1 = true := force (fun z => p1113 h z)
  have t1 : v a221 = true := force (fun z => p1083 h z)
  exact s14585 h t0 x0 t1
theorem p1115 (h : Rules v units) : v a233 = true → False := by
  intro x0
  have t0 : v a1 = true := force (fun z => p1113 h z)
  have t1 : v a109 = true := force (fun z => p1104 h z)
  exact s14597 h t0 t1 x0
theorem p1116 (h : Rules v units) : v a222 = false → False := by
  intro x0
  have t0 : v a108 = false := force (fun z => p1114 h z)
  have t1 : v a523 = false := force (fun z => p852 h z)
  have t2 : v a417 = false := force (fun z => p1085 h z)
  exact s22399 h t0 x0 t2 t1
theorem p1117 (h : Rules v units) : v a838 = false → False := by
  intro x0
  have t0 : v a222 = true := force (fun z => p1116 h z)
  have t1 : v a415 = true := force (fun z => p1098 h z)
  exact s31461 h t0 t1 x0
theorem p1118 (h : Rules v units) : v a718 = true → False := by
  intro x0
  have t0 : v a838 = true := force (fun z => p1117 h z)
  exact s31421 h t0 x0
theorem p1119 (h : Rules v units) : v a462 = false → False := by
  intro x0
  have t0 : v a718 = false := force (fun z => p1118 h z)
  have t1 : v a233 = false := force (fun z => p1115 h z)
  exact s31474 h t1 x0 t0
theorem p1120 (h : Rules v units) : v a15 = true → False := by
  intro x0
  have t0 : v a202 = true := force (fun z => p1110 h z)
  have t1 : v a106 = false := force (fun z => p1015 h z)
  have t2 : v a523 = false := force (fun z => p852 h z)
  have t3 : v a201 = false := force (fun z => p357 h x0 z)
  have t4 : v a321 = false := force (fun z => s14971 h x0 t0 z)
  have t5 : v a317 = true := force (fun z => s22114 h t1 t3 z t2)
  have t6 : v a972 = true := force (fun z => p639 h t4 z)
  have t7 : v a612 = true := force (fun z => s32940 h t5 z)
  exact s32935 h t7 t6
theorem p1121 (h : Rules v units) : v a283 = false → False := by
  intro x0
  have t0 : v a15 = false := force (fun z => p1120 h z)
  have t1 : v a393 = false := force (fun z => p1093 h z)
  exact p430 h x0 t1 t0
theorem p1122 (h : Rules v units) : v a395 = false → False := by
  intro x0
  have t0 : v a15 = false := force (fun z => p1120 h z)
  have t1 : v a284 = false := force (fun z => p1112 h z)
  exact p431 h t1 x0 t0
theorem p1123 (h : Rules v units) : v a612 = false → False := by
  intro x0
  have t0 : v a283 = true := force (fun z => p1121 h z)
  exact s32936 h t0 x0
theorem p1124 (h : Rules v units) : v a525 = false → False := by
  intro x0
  have t0 : v a395 = true := force (fun z => p1122 h z)
  have t1 : v a373 = false := force (fun z => p1092 h z)
  exact s11637 h t1 t0 x0
theorem p1125 (h : Rules v units) : v a972 = true → False := by
  intro x0
  have t0 : v a612 = true := force (fun z => p1123 h z)
  exact s32935 h t0 x0
theorem p1126 (h : Rules v units) : v a659 = false → False := by
  intro x0
  have t0 : v a525 = true := force (fun z => p1124 h z)
  exact s35526 h t0 x0
theorem p1127 (h : Rules v units) : v a478 = false → False := by
  intro x0
  have t0 : v a972 = false := force (fun z => p1125 h z)
  have t1 : v a305 = false := force (fun z => p1107 h z)
  exact p637 h t0 t1 x0
theorem p1128 (h : Rules v units) : v a1019 = true → False := by
  intro x0
  have t0 : v a659 = true := force (fun z => p1126 h z)
  exact s35520 h t0 x0
theorem p1129 (h : Rules v units) : v a511 = true → False := by
  intro x0
  have t0 : v a478 = true := force (fun z => p1127 h z)
  exact p397 h t0 x0
theorem p1130 (h : Rules v units) : v a553 = false → False := by
  intro x0
  have t0 : v a1019 = false := force (fun z => p1128 h z)
  exact p681 h x0 t0
theorem p1131 (h : Rules v units) : v a541 = false → False := by
  intro x0
  have t0 : v a511 = false := force (fun z => p1129 h z)
  exact p1043 h x0 t0
theorem p1132 (h : Rules v units) : False := by
  have t0 : v a553 = true := force (fun z => p1130 h z)
  have t1 : v a541 = true := force (fun z => p1131 h z)
  have t2 : v a462 = true := force (fun z => p1119 h z)
  exact s18790 h t2 t1 t0
theorem endpoint (g : Coloring) (hp : Packet g)
    (h0 : g 6 7 8 = true)
    (h1 : g 7 8 9 = true)
    (h2 : g 2 3 4 = false)
    (h3 : g 11 12 13 = false)
    (h4 : g 4 6 8 = false)
    (h5 : g 7 9 11 = true)
    : Outcome g := by
  apply Classical.byContradiction;intro hn
  apply p1132 (v:=atomValue g)
  apply rules hp hn
  intro u hu
  simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
#print axioms endpoint
end W386H1FT
