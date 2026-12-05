import SevenFiniteCore

namespace Erickson432
open EricksonSevenFinite
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem cover_17 : Covered 17 0x8000 :=
  (checked (w:=⟨0,6,0,⟨0,0,2,1,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))

theorem cover_18 : Covered 18 0x8000 :=
  (checked (w:=⟨1,5,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))

theorem cover_20 : Covered 20 0x8000 :=
  (checked (w:=⟨2,4,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))

theorem cover_24 : Covered 24 0x8000 :=
  (checked (w:=⟨1,6,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))

theorem cover_25 : Covered 25 0x8000 :=
  (checked (w:=⟨2,5,0,⟨1,2,2,1,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))

theorem cover_27 : Covered 27 0x8000 :=
  (checked (w:=⟨2,5,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))

theorem cover_28 : Covered 28 0x4008000 :=
  (checked (w:=⟨3,5,0,⟨2,2,1,2,0,0,2,0,0⟩⟩) (mask:=0x4008000) (by decide +kernel))

theorem cover_29 : Covered 29 0x4000000 :=
  (checked (w:=⟨0,7,0,⟨0,0,2,2,0,0,0,0,0⟩⟩) (mask:=0x4000000) (by decide +kernel))

theorem cover_30 : Covered 30 0x8000 :=
  (checked (w:=⟨0,8,0,⟨0,0,2,1,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))

theorem cover_31 : Covered 31 0x4000000 :=
  (checked (w:=⟨1,7,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x4000000) (by decide +kernel))

theorem cover_32 : Covered 32 0x8000 :=
  (checked (w:=⟨2,6,0,⟨1,2,2,1,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))

theorem cover_33 : Covered 33 0x104008000 :=
  (checked (w:=⟨3,7,0,⟨1,2,0,2,0,0,2,0,0⟩⟩) (mask:=0x104008000) (by decide +kernel))

theorem cover_34 : Covered 34 0x4000000 :=
  (checked (w:=⟨2,8,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x4000000) (by decide +kernel))

theorem cover_36 : Covered 36 0x100008000 :=
  (checked (w:=⟨4,6,0,⟨1,2,0,2,0,0,2,0,0⟩⟩) (mask:=0x100008000) (by decide +kernel))

theorem cover_37 : Covered 37 0x4000000 :=
  (checked (w:=⟨0,8,0,⟨0,0,2,2,0,0,0,0,0⟩⟩) (mask:=0x4000000) (by decide +kernel))

theorem cover_39 : Covered 39 0x100008000 :=
  (checked (w:=⟨1,8,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x100008000) (by decide +kernel))

theorem cover_40 : Covered 40 0x4000000 :=
  (checked (w:=⟨2,7,0,⟨1,2,2,1,0,0,2,0,0⟩⟩) (mask:=0x4000000) (by decide +kernel))

theorem cover_41 : Covered 41 0x8100008000 :=
  (union (checked (w:=⟨3,6,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8000008000) (by decide +kernel)) (checked (w:=⟨2,8,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x100000000) (by decide +kernel)))

theorem cover_42 : Covered 42 0x18104008000 :=
  (union (checked (w:=⟨3,6,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x18104000000) (by decide +kernel)) (checked (w:=⟨2,9,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x8000) (by decide +kernel)))

theorem cover_43 : Covered 43 0x10004000000 :=
  (checked (w:=⟨5,5,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x10004000000) (by decide +kernel))

theorem cover_44 : Covered 44 0x8100008000 :=
  (checked (w:=⟨2,7,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8100008000) (by decide +kernel))

theorem cover_45 : Covered 45 0x90004000000 :=
  (checked (w:=⟨1,8,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x90004000000) (by decide +kernel))

theorem cover_47 : Covered 47 0x8100008000 :=
  (checked (w:=⟨0,10,0,⟨0,0,2,1,0,0,0,0,0⟩⟩) (mask:=0x8100008000) (by decide +kernel))

theorem cover_48 : Covered 48 0x90004000000 :=
  (checked (w:=⟨1,9,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x90004000000) (by decide +kernel))

theorem cover_49 : Covered 49 0x8100008000 :=
  (union (checked (w:=⟨1,10,0,⟨0,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x8000008000) (by decide +kernel)) (checked (w:=⟨5,6,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x100000000) (by decide +kernel)))

theorem cover_50 : Covered 50 0x90004000000 :=
  (union (checked (w:=⟨2,9,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x90000000000) (by decide +kernel)) (checked (w:=⟨4,9,0,⟨0,2,0,2,0,0,2,0,0⟩⟩) (mask:=0x4000000) (by decide +kernel)))

theorem cover_52 : Covered 52 0x8100008000 :=
  (union (checked (w:=⟨3,7,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8100000000) (by decide +kernel)) (checked (w:=⟨3,9,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel)))

theorem cover_53 : Covered 53 0x90004000000 :=
  (checked (w:=⟨5,6,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x90004000000) (by decide +kernel))

theorem cover_54 : Covered 54 0x8100008000 :=
  (checked (w:=⟨2,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8100008000) (by decide +kernel))

theorem cover_55 : Covered 55 0x98104008000 :=
  (union (checked (w:=⟨1,9,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x98104000000) (by decide +kernel)) (checked (w:=⟨5,8,0,⟨1,2,0,2,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel)))

theorem cover_56 : Covered 56 0x90004000000 :=
  (checked (w:=⟨0,10,0,⟨0,0,2,2,0,0,0,0,0⟩⟩) (mask:=0x90004000000) (by decide +kernel))

theorem cover_57 : Covered 57 0x8100008000 :=
  (checked (w:=⟨0,11,0,⟨0,0,2,1,0,0,0,0,0⟩⟩) (mask:=0x8100008000) (by decide +kernel))

theorem cover_58 : Covered 58 0x100090004000000 :=
  (checked (w:=⟨1,10,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x100090004000000) (by decide +kernel))

theorem cover_60 : Covered 60 0x200008100008000 :=
  (union (checked (w:=⟨6,6,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x200008100000000) (by decide +kernel)) (checked (w:=⟨7,8,0,⟨0,1,1,1,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel)))

theorem cover_61 : Covered 61 0x500090004000000 :=
  (union (checked (w:=⟨2,11,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x500080004000000) (by decide +kernel)) (checked (w:=⟨3,10,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x10000000000) (by decide +kernel)))

theorem cover_62 : Covered 62 0x200008100008000 :=
  (union (checked (w:=⟨3,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x200008000008000) (by decide +kernel)) (checked (w:=⟨4,10,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x100000000) (by decide +kernel)))

theorem cover_63 : Covered 63 0x500090004000000 :=
  (checked (w:=⟨3,8,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x500090004000000) (by decide +kernel))

theorem cover_65 : Covered 65 0x4200008100008000 :=
  (checked (w:=⟨2,9,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x4200008100008000) (by decide +kernel))

theorem cover_66 : Covered 66 0x2c700098104008000 :=
  (union (checked (w:=⟨1,10,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x2c600098104000000) (by decide +kernel)) (union (checked (w:=⟨3,9,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x100000000000000) (by decide +kernel)) (checked (w:=⟨4,10,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_67 : Covered 67 0x8500090004000000 :=
  (union (checked (w:=⟨0,11,0,⟨0,0,2,2,0,0,0,0,0⟩⟩) (mask:=0x8400090004000000) (by decide +kernel)) (checked (w:=⟨6,7,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x100000000000000) (by decide +kernel)))

theorem cover_69 : Covered 69 0x24200008100008000 :=
  (union (checked (w:=⟨1,11,0,⟨0,1,2,2,0,0,1,0,0⟩⟩) (mask:=0x24200000100008000) (by decide +kernel)) (checked (w:=⟨4,8,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x8000000000) (by decide +kernel)))

theorem cover_70 : Covered 70 0x8500090004000000 :=
  (union (checked (w:=⟨4,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8100090004000000) (by decide +kernel)) (checked (w:=⟨1,12,0,⟨0,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x400000000000000) (by decide +kernel)))

theorem cover_72 : Covered 72 0x24200008100008000 :=
  (union (checked (w:=⟨6,8,0,⟨2,2,1,1,0,0,2,0,0⟩⟩) (mask:=0x24200008100000000) (by decide +kernel)) (checked (w:=⟨2,12,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x8000) (by decide +kernel)))

theorem cover_73 : Covered 73 0x8500090004000000 :=
  (union (checked (w:=⟨6,7,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8500010004000000) (by decide +kernel)) (checked (w:=⟨5,11,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x80000000000) (by decide +kernel)))

theorem cover_74 : Covered 74 0x24200008100008000 :=
  (union (checked (w:=⟨3,11,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x24200000100000000) (by decide +kernel)) (checked (w:=⟨3,9,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8000008000) (by decide +kernel)))

theorem cover_75 : Covered 75 0x2c700098104008000 :=
  (union (checked (w:=⟨3,9,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x24600098104000000) (by decide +kernel)) (union (checked (w:=⟨3,12,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x8100000000000000) (by decide +kernel)) (checked (w:=⟨4,8,1,⟨2,1,2,1,0,1,2,2,1⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_76 : Covered 76 0x8500090004000000 :=
  (union (checked (w:=⟨3,9,0,⟨2,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x8500010000000000) (by decide +kernel)) (checked (w:=⟨7,9,0,⟨1,1,1,2,0,0,2,0,0⟩⟩) (mask:=0x80004000000) (by decide +kernel)))

theorem cover_77 : Covered 77 0x24200008100008000 :=
  (union (checked (w:=⟨2,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x4200008100008000) (by decide +kernel)) (checked (w:=⟨5,8,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x20000000000000000) (by decide +kernel)))

theorem cover_78 : Covered 78 0x10008500090004000000 :=
  (checked (w:=⟨3,10,0,⟨1,0,2,1,0,0,2,0,0⟩⟩) (mask:=0x10008500090004000000) (by decide +kernel))

theorem cover_80 : Covered 80 0x20024200008100008000 :=
  (union (checked (w:=⟨0,13,0,⟨0,0,2,1,0,0,0,0,0⟩⟩) (mask:=0x20024000008100008000) (by decide +kernel)) (checked (w:=⟨6,8,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x200000000000000) (by decide +kernel)))

theorem cover_81 : Covered 81 0x50008500090004000000 :=
  (union (checked (w:=⟨1,12,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x50008100090004000000) (by decide +kernel)) (checked (w:=⟨6,9,0,⟨2,1,1,2,0,0,2,0,0⟩⟩) (mask:=0x400000000000000) (by decide +kernel)))

theorem cover_82 : Covered 82 0x20024200008100008000 :=
  (union (checked (w:=⟨4,9,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x20024000008100000000) (by decide +kernel)) (checked (w:=⟨2,12,0,⟨0,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x200000000008000) (by decide +kernel)))

theorem cover_83 : Covered 83 0x50008500090004000000 :=
  (union (checked (w:=⟨4,9,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x50008000090004000000) (by decide +kernel)) (checked (w:=⟨2,13,0,⟨0,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x500000000000000) (by decide +kernel)))

theorem cover_85 : Covered 85 0x420024200008100008000 :=
  (union (checked (w:=⟨5,9,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x420024200000100000000) (by decide +kernel)) (checked (w:=⟨3,12,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000008000) (by decide +kernel)))

theorem cover_86 : Covered 86 0x850008500090004000000 :=
  (union (checked (w:=⟨6,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x810008100090000000000) (by decide +kernel)) (checked (w:=⟨4,13,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x40000400000004000000) (by decide +kernel)))

theorem cover_87 : Covered 87 0x2420024200008100008000 :=
  (union (checked (w:=⟨6,8,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x2420024200008100000000) (by decide +kernel)) (checked (w:=⟨3,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel)))

theorem cover_88 : Covered 88 0x6c7002c700098104008000 :=
  (union (checked (w:=⟨3,10,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x6c30024600098104000000) (by decide +kernel)) (union (checked (w:=⟨4,13,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x40008100000000000000) (by decide +kernel)) (checked (w:=⟨6,11,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_89 : Covered 89 0x4850008500090004000000 :=
  (union (checked (w:=⟨4,17,0,⟨1,1,1,2,0,0,2,0,0⟩⟩) (mask:=0x4850008400000004000000) (by decide +kernel)) (union (checked (w:=⟨6,12,0,⟨2,2,2,1,0,0,0,0,0⟩⟩) (mask:=0x100080000000000) (by decide +kernel)) (checked (w:=⟨2,11,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x10000000000) (by decide +kernel))))

theorem cover_91 : Covered 91 0x2420024200008100008000 :=
  (union (checked (w:=⟨1,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x2420024200008100000000) (by decide +kernel)) (checked (w:=⟨9,9,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel)))

theorem cover_92 : Covered 92 0x4850008500090004000000 :=
  (union (checked (w:=⟨0,13,0,⟨0,0,2,2,0,0,0,0,0⟩⟩) (mask:=0x4850008400090004000000) (by decide +kernel)) (checked (w:=⟨5,9,0,⟨1,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x100000000000000) (by decide +kernel)))

theorem cover_93 : Covered 93 0x2420024200008100008000 :=
  (union (checked (w:=⟨0,14,0,⟨0,0,2,1,0,0,0,0,0⟩⟩) (mask:=0x2420024000008100008000) (by decide +kernel)) (checked (w:=⟨5,9,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x200000000000000) (by decide +kernel)))

theorem cover_94 : Covered 94 0x206c7002c700098104008000 :=
  (union (checked (w:=⟨1,13,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x206c7002c100090104008000) (by decide +kernel)) (union (checked (w:=⟨7,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x200008000000000) (by decide +kernel)) (checked (w:=⟨5,12,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x400000000000000) (by decide +kernel))))

theorem cover_95 : Covered 95 0x4850008500090004000000 :=
  (union (checked (w:=⟨1,14,0,⟨0,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x4850008500080004000000) (by decide +kernel)) (checked (w:=⟨7,8,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x10000000000) (by decide +kernel)))

theorem cover_96 : Covered 96 0x202420024200008100008000 :=
  (union (checked (w:=⟨4,10,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x202020024000008100000000) (by decide +kernel)) (checked (w:=⟨5,9,1,⟨1,2,2,1,0,1,2,2,1⟩⟩) (mask:=0x400000200000000008000) (by decide +kernel)))

theorem cover_97 : Covered 97 0x804850008500090004000000 :=
  (union (checked (w:=⟨2,14,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x4850008500080004000000) (by decide +kernel)) (checked (w:=⟨4,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x800000000000010000000000) (by decide +kernel)))

theorem cover_99 : Covered 99 0x202420024200008100008000 :=
  (union (checked (w:=⟨3,13,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x202420024200000100000000) (by decide +kernel)) (checked (w:=⟨4,14,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x8000008000) (by decide +kernel)))

theorem cover_100 : Covered 100 0x804850008500090004000000 :=
  (union (checked (w:=⟨3,14,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x4850008500080004000000) (by decide +kernel)) (checked (w:=⟨8,10,0,⟨0,2,1,2,0,0,2,0,0⟩⟩) (mask:=0x800000000000010000000000) (by decide +kernel)))

theorem cover_101 : Covered 101 0x8202420024200008100008000 :=
  (union (checked (w:=⟨7,10,0,⟨2,2,1,1,0,0,2,0,0⟩⟩) (mask:=0x8202420024200000100000000) (by decide +kernel)) (checked (w:=⟨3,11,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8000008000) (by decide +kernel)))

theorem cover_102 : Covered 102 0x10804850008500090004000000 :=
  (union (checked (w:=⟨4,11,0,⟨1,0,2,1,0,0,2,0,0⟩⟩) (mask:=0x10804810000500090004000000) (by decide +kernel)) (checked (w:=⟨9,10,0,⟨0,0,1,2,0,0,2,0,0⟩⟩) (mask:=0x40008000000000000000) (by decide +kernel)))

theorem cover_104 : Covered 104 0x28202420024200008100008000 :=
  (union (checked (w:=⟨2,12,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x28202400004200008100008000) (by decide +kernel)) (checked (w:=⟨7,10,0,⟨2,1,1,2,0,0,2,0,0⟩⟩) (mask:=0x20020000000000000000) (by decide +kernel)))

theorem cover_105 : Covered 105 0x50804850008500090004000000 :=
  (union (checked (w:=⟨3,12,0,⟨1,0,2,1,0,0,2,0,0⟩⟩) (mask:=0x50804810008500090004000000) (by decide +kernel)) (checked (w:=⟨5,14,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x40000000000000000000) (by decide +kernel)))

theorem cover_108 : Covered 108 0x128202420024200008100008000 :=
  (union (checked (w:=⟨1,14,0,⟨0,1,2,2,0,0,1,0,0⟩⟩) (mask:=0x128202420024200000100008000) (by decide +kernel)) (checked (w:=⟨5,10,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8000000000) (by decide +kernel)))

theorem cover_109 : Covered 109 0x250804850008500090004000000 :=
  (union (checked (w:=⟨1,15,0,⟨0,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x250004850008500080004000000) (by decide +kernel)) (checked (w:=⟨6,10,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x800000000000010000000000) (by decide +kernel)))

theorem cover_111 : Covered 111 0x1128202420024200008100008000 :=
  (union (checked (w:=⟨7,9,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x1128002420024200008100000000) (by decide +kernel)) (union (checked (w:=⟨4,11,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x200000000000000000000000) (by decide +kernel)) (checked (w:=⟨2,15,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_112 : Covered 112 0x2250804850008500090004000000 :=
  (union (checked (w:=⟨4,11,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x2250804050008000090004000000) (by decide +kernel)) (checked (w:=⟨3,15,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x800000500000000000000) (by decide +kernel)))

theorem cover_114 : Covered 114 0x1128202420024200008100008000 :=
  (union (checked (w:=⟨10,11,0,⟨1,0,1,1,0,0,2,0,0⟩⟩) (mask:=0x1028200420024200000000008000) (by decide +kernel)) (union (checked (w:=⟨3,15,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x100002000000000008000000000) (by decide +kernel)) (checked (w:=⟨5,11,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x100000000) (by decide +kernel))))

theorem cover_115 : Covered 115 0x2250804850008500090004000000 :=
  (union (checked (w:=⟨7,12,0,⟨2,2,1,1,0,0,2,0,0⟩⟩) (mask:=0x2250804810000100010000000000) (by decide +kernel)) (union (checked (w:=⟨10,11,0,⟨1,1,1,1,0,0,2,0,0⟩⟩) (mask:=0x40008400080000000000) (by decide +kernel)) (checked (w:=⟨6,14,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x4000000) (by decide +kernel))))

theorem cover_116 : Covered 116 0x1128202420024200008100008000 :=
  (union (checked (w:=⟨6,10,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x1128200000024000008100000000) (by decide +kernel)) (union (checked (w:=⟨3,12,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x2400000200000000008000) (by decide +kernel)) (checked (w:=⟨6,14,0,⟨2,1,1,2,0,0,2,0,0⟩⟩) (mask:=0x20000000000000000000) (by decide +kernel))))

theorem cover_117 : Covered 117 0x103378e06c7002c700098104008000 :=
  (union (union (checked (w:=⟨3,12,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x103138e06c30024600098104000000) (by decide +kernel)) (checked (w:=⟨6,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x240000000008000000000000000) (by decide +kernel))) (union (checked (w:=⟨8,13,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x40000100000000000000) (by decide +kernel)) (checked (w:=⟨7,8,1,⟨2,1,2,1,0,1,2,2,1⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_118 : Covered 118 0x2250804850008500090004000000 :=
  (union (checked (w:=⟨7,10,0,⟨1,0,2,1,0,0,2,0,0⟩⟩) (mask:=0x2210804810000500010004000000) (by decide +kernel)) (checked (w:=⟨4,15,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x40000040008000080000000000) (by decide +kernel)))

theorem cover_119 : Covered 119 0x101128202420024200008100008000 :=
  (union (checked (w:=⟨2,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x101028202400004200008100008000) (by decide +kernel)) (checked (w:=⟨7,10,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x100000020020000000000000000) (by decide +kernel)))

theorem cover_120 : Covered 120 0xf03378e06c7002c700098104008000 :=
  (union (checked (w:=⟨1,14,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0xf03178e06c3002c600098104000000) (by decide +kernel)) (union (checked (w:=⟨7,13,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x200000040000000000000008000) (by decide +kernel)) (checked (w:=⟨3,13,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x100000000000000) (by decide +kernel))))

theorem cover_121 : Covered 121 0x402250804850008500090004000000 :=
  (union (checked (w:=⟨0,15,0,⟨0,0,2,2,0,0,0,0,0⟩⟩) (mask:=0x402250804850008400090004000000) (by decide +kernel)) (checked (w:=⟨7,14,0,⟨2,2,2,1,0,0,0,0,0⟩⟩) (mask:=0x100000000000000) (by decide +kernel)))

theorem cover_122 : Covered 122 0x901128202420024200008100008000 :=
  (union (checked (w:=⟨0,16,0,⟨0,0,2,1,0,0,0,0,0⟩⟩) (mask:=0x901128002420024000008100008000) (by decide +kernel)) (checked (w:=⟨8,13,0,⟨2,1,2,2,0,0,1,0,0⟩⟩) (mask:=0x200000000200000000000000) (by decide +kernel)))

theorem cover_123 : Covered 123 0x2402250804850008500090004000000 :=
  (union (checked (w:=⟨1,15,0,⟨0,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x2402250804850008100090004000000) (by decide +kernel)) (checked (w:=⟨8,14,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x400000000000000) (by decide +kernel)))

theorem cover_124 : Covered 124 0x4901128202420024200008100008000 :=
  (union (checked (w:=⟨5,11,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x4900128002420024200008100000000) (by decide +kernel)) (union (checked (w:=⟨1,16,0,⟨0,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x1000000000000000000000008000) (by decide +kernel)) (checked (w:=⟨2,15,0,⟨0,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x200000000000000000000000) (by decide +kernel))))

theorem cover_125 : Covered 125 0xa402250804850008500090004000000 :=
  (union (checked (w:=⟨10,10,1,⟨1,0,1,1,0,1,2,2,2⟩⟩) (mask:=0xa402250804840008100080004000000) (by decide +kernel)) (union (checked (w:=⟨2,15,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x10000000010000000000) (by decide +kernel)) (checked (w:=⟨2,16,0,⟨0,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x400000000000000) (by decide +kernel))))

theorem cover_127 : Covered 127 0x4901128202420024200008100008000 :=
  (union (checked (w:=⟨4,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x4901128202020024000008100000000) (by decide +kernel)) (union (checked (w:=⟨7,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x400000200000000000000) (by decide +kernel)) (checked (w:=⟨3,15,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_128 : Covered 128 0xa402250804850008500090004000000 :=
  (union (checked (w:=⟨4,12,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0xa402250804050008000090004000000) (by decide +kernel)) (checked (w:=⟨8,10,0,⟨1,0,2,1,0,0,2,0,0⟩⟩) (mask:=0x800000500000000000000) (by decide +kernel)))

theorem cover_132 : Covered 132 0x84901128202420024200008100008000 :=
  (union (checked (w:=⟨4,15,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x84900120202420024000000100000000) (by decide +kernel)) (checked (w:=⟨3,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x1008000000000200008000008000) (by decide +kernel)))

theorem cover_133 : Covered 133 0x118ff03378e06c7002c700098104008000 :=
  (union (checked (w:=⟨3,13,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x118ed03138e06c30024600098104000000) (by decide +kernel)) (union (checked (w:=⟨4,16,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x1200240000040008100000000000000) (by decide +kernel)) (checked (w:=⟨11,11,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_134 : Covered 134 0x10a402250804850008500090004000000 :=
  (union (checked (w:=⟨10,11,0,⟨1,2,1,2,0,0,2,0,0⟩⟩) (mask:=0x102402210800050008000090000000000) (by decide +kernel)) (union (checked (w:=⟨5,16,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x8000040004000000500000000000000) (by decide +kernel)) (checked (w:=⟨9,13,0,⟨1,1,1,2,0,0,2,0,0⟩⟩) (mask:=0x800000000000004000000) (by decide +kernel))))

theorem cover_136 : Covered 136 0x1084901128202420024200008100008000 :=
  (union (checked (w:=⟨1,15,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x1084901128202420024200008100000000) (by decide +kernel)) (checked (w:=⟨5,15,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel)))

theorem cover_137 : Covered 137 0x410a402250804850008500090004000000 :=
  (union (checked (w:=⟨0,16,0,⟨0,0,2,2,0,0,0,0,0⟩⟩) (mask:=0x4108402250804850008400090004000000) (by decide +kernel)) (checked (w:=⟨9,10,0,⟨2,2,1,0,0,0,2,0,0⟩⟩) (mask:=0x2000000000000000100000000000000) (by decide +kernel)))

theorem cover_139 : Covered 139 0x1084901128202420024200008100008000 :=
  (union (checked (w:=⟨1,16,0,⟨0,1,2,2,0,0,1,0,0⟩⟩) (mask:=0x1084900128202420024200000100008000) (by decide +kernel)) (checked (w:=⟨5,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x1000000000000000008000000000) (by decide +kernel)))

theorem cover_140 : Covered 140 0x410a402250804850008500090004000000 :=
  (union (checked (w:=⟨1,17,0,⟨0,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x410a400250004850008500080004000000) (by decide +kernel)) (checked (w:=⟨5,12,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x2000800000000000010000000000) (by decide +kernel)))

theorem cover_141 : Covered 141 0x1084901128202420024200008100008000 :=
  (union (checked (w:=⟨5,12,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x1084900128002420024200008100000000) (by decide +kernel)) (union (checked (w:=⟨5,12,1,⟨1,2,2,1,0,1,2,2,1⟩⟩) (mask:=0x200000000000000000008000) (by decide +kernel)) (checked (w:=⟨2,17,0,⟨0,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x1000000000000000000000000000) (by decide +kernel))))

theorem cover_142 : Covered 142 0x410a402250804850008500090004000000 :=
  (union (checked (w:=⟨2,17,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x410a400250004850008500080004000000) (by decide +kernel)) (checked (w:=⟨3,16,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x2000800000000000010000000000) (by decide +kernel)))

theorem cover_144 : Covered 144 0x201084901128202420024200008100008000 :=
  (union (checked (w:=⟨4,13,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x201004901128202020024000008100000000) (by decide +kernel)) (union (checked (w:=⟨3,16,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x80000000000400000200000000000000) (by decide +kernel)) (checked (w:=⟨4,17,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_145 : Covered 145 0x40410a402250804850008500090004000000 :=
  (union (checked (w:=⟨4,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x40400a402250804050008000090004000000) (by decide +kernel)) (checked (w:=⟨3,17,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x100000000000800000500000000000000) (by decide +kernel)))

theorem cover_147 : Covered 147 0x1201084901128202420024200008100008000 :=
  (union (union (checked (w:=⟨5,13,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x1201084900120200420024000000100000000) (by decide +kernel)) (checked (w:=⟨9,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x1008002000000000008000000000) (by decide +kernel))) (union (checked (w:=⟨7,10,0,⟨2,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x200000000000000) (by decide +kernel)) (checked (w:=⟨4,16,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_148 : Covered 148 0x240410a402250804850008500090004000000 :=
  (union (union (checked (w:=⟨9,11,0,⟨2,0,1,2,0,0,2,0,0⟩⟩) (mask:=0x240400a002210004810000100010004000000) (by decide +kernel)) (checked (w:=⟨3,14,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x100000040800000008400000000000000) (by decide +kernel))) (union (checked (w:=⟨4,16,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x400000000000000000080000000000) (by decide +kernel)) (checked (w:=⟨8,13,0,⟨2,1,1,2,0,0,2,0,0⟩⟩) (mask:=0x40000000000000000000) (by decide +kernel))))

theorem cover_149 : Covered 149 0x9201084901128202420024200008100008000 :=
  (union (checked (w:=⟨10,10,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x9201084101020200420024200000100000000) (by decide +kernel)) (union (checked (w:=⟨3,14,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x8002000000000008000008000) (by decide +kernel)) (checked (w:=⟨7,15,0,⟨2,2,0,2,0,0,2,0,0⟩⟩) (mask:=0x800100000000000000000000000000) (by decide +kernel))))

theorem cover_150 : Covered 150 0x3b60718ff03378e06c7002c700098104008000 :=
  (union (union (checked (w:=⟨3,14,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x3b60518cd03138e06c30024600098104000000) (by decide +kernel)) (checked (w:=⟨5,17,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x2003200040000040008100000000000000) (by decide +kernel))) (union (checked (w:=⟨7,15,0,⟨2,2,1,2,0,0,2,0,0⟩⟩) (mask:=0x200000000000000000000000000) (by decide +kernel)) (checked (w:=⟨8,9,1,⟨2,1,2,1,0,1,2,1,2⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_151 : Covered 151 0x1240410a402250804850008500090004000000 :=
  (union (checked (w:=⟨3,14,0,⟨2,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x1240010a002050804800008400010000000000) (by decide +kernel)) (union (checked (w:=⟨7,16,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x4000000200000040000100080004000000) (by decide +kernel)) (checked (w:=⟨8,14,0,⟨2,2,1,1,0,0,2,0,0⟩⟩) (mask:=0x400000000010000000000000000000) (by decide +kernel))))

theorem cover_152 : Covered 152 0x29201084901128202420024200008100008000 :=
  (union (checked (w:=⟨2,15,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x29201084101028202400004200008100008000) (by decide +kernel)) (union (checked (w:=⟨5,16,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x800100000000020000000000000000) (by decide +kernel)) (checked (w:=⟨7,16,0,⟨2,1,1,2,0,0,2,0,0⟩⟩) (mask:=0x20000000000000000000) (by decide +kernel))))

theorem cover_153 : Covered 153 0x9240410a402250804850008500090004000000 :=
  (union (checked (w:=⟨3,15,0,⟨1,0,2,1,0,0,2,0,0⟩⟩) (mask:=0x9240410a402050804810008500090004000000) (by decide +kernel)) (union (checked (w:=⟨5,16,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x200000000000000000000000000) (by decide +kernel)) (checked (w:=⟨9,15,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x40000000000000000000) (by decide +kernel))))

theorem cover_157 : Covered 157 0x129201084901128202420024200008100008000 :=
  (union (checked (w:=⟨8,11,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x129201084900128002420024200008100000000) (by decide +kernel)) (union (checked (w:=⟨5,13,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x1000200000000000000000000000) (by decide +kernel)) (checked (w:=⟨2,16,0,⟨1,2,2,1,0,0,2,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_158 : Covered 158 0x29240410a402250804850008500090004000000 :=
  (union (checked (w:=⟨2,18,0,⟨0,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x29240410a400250004050008500080000000000) (by decide +kernel)) (union (checked (w:=⟨5,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x2000800000000000010004000000) (by decide +kernel)) (checked (w:=⟨9,11,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x800000000000000000000) (by decide +kernel))))

theorem cover_159 : Covered 159 0x129201084901128202420024200008100008000 :=
  (union (checked (w:=⟨2,18,0,⟨1,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x129201080901128002020024000008000008000) (by decide +kernel)) (checked (w:=⟨3,17,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x4000000200400000200000100000000) (by decide +kernel)))

theorem cover_160 : Covered 160 0x29240410a402250804850008500090004000000 :=
  (union (checked (w:=⟨4,17,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x292004100402250804050008000010000000000) (by decide +kernel)) (union (checked (w:=⟨3,17,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x400008000000000800000400000004000000) (by decide +kernel)) (checked (w:=⟨6,17,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x2000000000000000100080000000000) (by decide +kernel))))

theorem cover_162 : Covered 162 0x8129201084901128202420024200008100008000 :=
  (union (union (checked (w:=⟨4,14,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x8128201004901128202020024000008100000000) (by decide +kernel)) (checked (w:=⟨4,17,0,⟨2,1,2,2,0,0,1,0,0⟩⟩) (mask:=0x1000080000000000000000200000000000000) (by decide +kernel))) (union (checked (w:=⟨6,17,0,⟨1,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x400000000000000000000) (by decide +kernel)) (checked (w:=⟨4,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_163 : Covered 163 0x1029240410a402250804850008500090004000000 :=
  (union (checked (w:=⟨4,14,0,⟨0,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x10290404008402250804050008000090004000000) (by decide +kernel)) (union (checked (w:=⟨4,18,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x2000102000000000000000500000000000000) (by decide +kernel)) (checked (w:=⟨7,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x800000000000000000000) (by decide +kernel))))

theorem cover_165 : Covered 165 0x48129201084901128202420024200008100008000 :=
  (union (checked (w:=⟨7,12,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x48129001084900128002420024200008100000000) (by decide +kernel)) (union (checked (w:=⟨7,11,0,⟨2,0,2,2,0,0,2,0,0⟩⟩) (mask:=0x200000001000200000000000000000000000) (by decide +kernel)) (checked (w:=⟨7,16,0,⟨2,2,2,2,0,0,0,0,0⟩⟩) (mask:=0x8000) (by decide +kernel))))

theorem cover_166 : Covered 166 0x9029240410a402250804850008500090004000000 :=
  (union (checked (w:=⟨8,12,0,⟨1,1,2,1,0,0,2,0,0⟩⟩) (mask:=0x9029200410a000250804840008000010000000000) (by decide +kernel)) (union (checked (w:=⟨3,14,1,⟨1,1,2,2,0,1,2,1,2⟩⟩) (mask:=0x400000402000000010000400080004000000) (by decide +kernel)) (checked (w:=⟨4,18,0,⟨2,2,2,1,0,0,1,0,0⟩⟩) (mask:=0x100000000000000) (by decide +kernel))))

theorem cover_168 : Covered 168 0x48129201084901128202420024200008100008000 :=
  (union (checked (w:=⟨3,15,0,⟨1,1,2,2,0,0,2,0,0⟩⟩) (mask:=0x48129201084901128202420024200008100000000) (by decide +kernel)) (checked (w:=⟨8,10,1,⟨2,1,2,1,0,1,2,1,2⟩⟩) (mask:=0x8000) (by decide +kernel)))

end Erickson432
