import lemmas.E1052SessionB3e8.Row724.Final

/-!
Independent literal contract for original E1052 H3 packet724.
Session sess-20261214-0606-b3e8.
Types are transcribed from original CellOrdinary18133 at61fa3e9.
The original search/certificate and f2f3/7a76 authorship are preserved.
-/

set_option autoImplicit false

namespace E1052SessionB3e8.Row724Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[570]? = some 18133 ∧
      WitegNumericInstructions.ordinaryCells[570]? = some
        0x1fdbbaed1bfb6d0001d637d410eadadd1efdaf6800f5d7ff7ffd5d756fd7fffffdffffff55b6ed7beb475b46fbfd7abbb001b01dae800f7adb5a3dbd1bab5f57dfd5bb75fd6d756f5e3dd7bea3bac07b5bbdf7dfbed7bef7f507b413ad7deb1ddf5d5adef7b5ff58eeebbefbed7dfbfafeb7ffdedf7df5ebdbbc1c7bebabbda3adb5dbbdef777dfd7f6eff5680ed07b6f7d77db6fb6fb7ab5b35 :=
  E1052SessionB3e8.Row724.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 18133
        0x1fdbbaed1bfb6d0001d637d410eadadd1efdaf6800f5d7ff7ffd5d756fd7fffffdffffff55b6ed7beb475b46fbfd7abbb001b01dae800f7adb5a3dbd1bab5f57dfd5bb75fd6d756f5e3dd7bea3bac07b5bbdf7dfbed7bef7f507b413ad7deb1ddf5d5adef7b5ff58eeebbefbed7dfbfafeb7ffdedf7df5ebdbbc1c7bebabbda3adb5dbbdef777dfd7f6eff5680ed07b6f7d77db6fb6fb7ab5b35 = true :=
  E1052SessionB3e8.Row724.accepted

theorem closed_exact :
    (WitegForest.searchMode 18133 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB3e8.Row724.closed

end E1052SessionB3e8.Row724Review
