import W51SingletonBank00
import W51SingletonBank01
import W51SingletonBank02
import W51SingletonBank03
import W51SingletonBank04
import W51SingletonBank05
import W51SingletonBank06
import W51SingletonBank07
import W51SingletonBank08

namespace W51.SingletonPhysical
open W51.ForcedSingletonLedger

private theorem period1 (c : Nat) (within : c≤2) : test 1 c=true := by
  exact inside 1 0 3 c W51.SingletonBank00.checked000 (by omega) (by omega)

private theorem period2 (c : Nat) (within : c≤2) : test 2 c=true := by
  exact inside 2 0 3 c W51.SingletonBank00.checked001 (by omega) (by omega)

private theorem period3 (c : Nat) (within : c≤6) : test 3 c=true := by
  exact inside 3 0 7 c W51.SingletonBank00.checked002 (by omega) (by omega)

private theorem period4 (c : Nat) (within : c≤8) : test 4 c=true := by
  exact inside 4 0 9 c W51.SingletonBank00.checked003 (by omega) (by omega)

private theorem period5 (c : Nat) (within : c≤9) : test 5 c=true := by
  exact inside 5 0 10 c W51.SingletonBank00.checked004 (by omega) (by omega)

private theorem period6 (c : Nat) (within : c≤11) : test 6 c=true := by
  exact inside 6 0 12 c W51.SingletonBank00.checked005 (by omega) (by omega)

private theorem period7 (c : Nat) (within : c≤20) : test 7 c=true := by
  exact inside 7 0 21 c W51.SingletonBank00.checked006 (by omega) (by omega)

private theorem period8 (c : Nat) (within : c≤16) : test 8 c=true := by
  exact inside 8 0 17 c W51.SingletonBank00.checked007 (by omega) (by omega)

private theorem period9 (c : Nat) (within : c≤19) : test 9 c=true := by
  exact inside 9 0 20 c W51.SingletonBank00.checked008 (by omega) (by omega)

private theorem period10 (c : Nat) (within : c≤22) : test 10 c=true := by
  exact inside 10 0 23 c W51.SingletonBank00.checked009 (by omega) (by omega)

private theorem period11 (c : Nat) (within : c≤33) : test 11 c=true := by
  exact inside 11 0 34 c W51.SingletonBank00.checked010 (by omega) (by omega)

private theorem period12 (c : Nat) (within : c≤24) : test 12 c=true := by
  exact inside 12 0 25 c W51.SingletonBank00.checked011 (by omega) (by omega)

private theorem period13 (c : Nat) (within : c≤38) : test 13 c=true := by
  exact inside 13 0 39 c W51.SingletonBank00.checked012 (by omega) (by omega)

private theorem period14 (c : Nat) (within : c≤28) : test 14 c=true := by
  exact inside 14 0 29 c W51.SingletonBank00.checked013 (by omega) (by omega)

private theorem period15 (c : Nat) (within : c≤30) : test 15 c=true := by
  exact inside 15 0 31 c W51.SingletonBank00.checked014 (by omega) (by omega)

private theorem period16 (c : Nat) (within : c≤47) : test 16 c=true := by
  exact inside 16 0 48 c W51.SingletonBank00.checked015 (by omega) (by omega)

private theorem period17 (c : Nat) (within : c≤50) : test 17 c=true := by
  by_cases part0 : c<42
  · exact inside 17 0 42 c W51.SingletonBank00.checked016 (by omega) (by omega)
  exact inside 17 42 9 c W51.SingletonBank00.checked017 (by omega) (by omega)

private theorem period18 (c : Nat) (within : c≤36) : test 18 c=true := by
  by_cases part0 : c<28
  · exact inside 18 0 28 c W51.SingletonBank00.checked018 (by omega) (by omega)
  exact inside 18 28 9 c W51.SingletonBank00.checked019 (by omega) (by omega)

private theorem period19 (c : Nat) (within : c≤37) : test 19 c=true := by
  by_cases part0 : c<18
  · exact inside 19 0 18 c W51.SingletonBank00.checked020 (by omega) (by omega)
  by_cases part1 : c<37
  · exact inside 19 18 19 c W51.SingletonBank00.checked021 (by omega) (by omega)
  exact inside 19 37 1 c W51.SingletonBank00.checked022 (by omega) (by omega)

private theorem period20 (c : Nat) (within : c≤52) : test 20 c=true := by
  by_cases part0 : c<12
  · exact inside 20 0 12 c W51.SingletonBank00.checked023 (by omega) (by omega)
  by_cases part1 : c<24
  · exact inside 20 12 12 c W51.SingletonBank00.checked024 (by omega) (by omega)
  by_cases part2 : c<37
  · exact inside 20 24 13 c W51.SingletonBank00.checked025 (by omega) (by omega)
  by_cases part3 : c<50
  · exact inside 20 37 13 c W51.SingletonBank00.checked026 (by omega) (by omega)
  exact inside 20 50 3 c W51.SingletonBank00.checked027 (by omega) (by omega)

private theorem period21 (c : Nat) (within : c≤64) : test 21 c=true := by
  by_cases part0 : c<8
  · exact inside 21 0 8 c W51.SingletonBank01.checked028 (by omega) (by omega)
  by_cases part1 : c<16
  · exact inside 21 8 8 c W51.SingletonBank01.checked029 (by omega) (by omega)
  by_cases part2 : c<24
  · exact inside 21 16 8 c W51.SingletonBank01.checked030 (by omega) (by omega)
  by_cases part3 : c<32
  · exact inside 21 24 8 c W51.SingletonBank01.checked031 (by omega) (by omega)
  by_cases part4 : c<40
  · exact inside 21 32 8 c W51.SingletonBank01.checked032 (by omega) (by omega)
  by_cases part5 : c<48
  · exact inside 21 40 8 c W51.SingletonBank01.checked033 (by omega) (by omega)
  by_cases part6 : c<56
  · exact inside 21 48 8 c W51.SingletonBank01.checked034 (by omega) (by omega)
  by_cases part7 : c<64
  · exact inside 21 56 8 c W51.SingletonBank01.checked035 (by omega) (by omega)
  exact inside 21 64 1 c W51.SingletonBank01.checked036 (by omega) (by omega)

private theorem period22 (c : Nat) (within : c≤59) : test 22 c=true := by
  by_cases part0 : c<5
  · exact inside 22 0 5 c W51.SingletonBank01.checked037 (by omega) (by omega)
  by_cases part1 : c<10
  · exact inside 22 5 5 c W51.SingletonBank01.checked038 (by omega) (by omega)
  by_cases part2 : c<15
  · exact inside 22 10 5 c W51.SingletonBank01.checked039 (by omega) (by omega)
  by_cases part3 : c<20
  · exact inside 22 15 5 c W51.SingletonBank01.checked040 (by omega) (by omega)
  by_cases part4 : c<25
  · exact inside 22 20 5 c W51.SingletonBank02.checked041 (by omega) (by omega)
  by_cases part5 : c<31
  · exact inside 22 25 6 c W51.SingletonBank02.checked042 (by omega) (by omega)
  by_cases part6 : c<37
  · exact inside 22 31 6 c W51.SingletonBank02.checked043 (by omega) (by omega)
  by_cases part7 : c<43
  · exact inside 22 37 6 c W51.SingletonBank02.checked044 (by omega) (by omega)
  by_cases part8 : c<49
  · exact inside 22 43 6 c W51.SingletonBank02.checked045 (by omega) (by omega)
  by_cases part9 : c<55
  · exact inside 22 49 6 c W51.SingletonBank02.checked046 (by omega) (by omega)
  exact inside 22 55 5 c W51.SingletonBank02.checked047 (by omega) (by omega)

private theorem period23 (c : Nat) (within : c≤46) : test 23 c=true := by
  by_cases part0 : c<3
  · exact inside 23 0 3 c W51.SingletonBank02.checked048 (by omega) (by omega)
  by_cases part1 : c<6
  · exact inside 23 3 3 c W51.SingletonBank02.checked049 (by omega) (by omega)
  by_cases part2 : c<9
  · exact inside 23 6 3 c W51.SingletonBank02.checked050 (by omega) (by omega)
  by_cases part3 : c<12
  · exact inside 23 9 3 c W51.SingletonBank02.checked051 (by omega) (by omega)
  by_cases part4 : c<15
  · exact inside 23 12 3 c W51.SingletonBank02.checked052 (by omega) (by omega)
  by_cases part5 : c<18
  · exact inside 23 15 3 c W51.SingletonBank03.checked053 (by omega) (by omega)
  by_cases part6 : c<21
  · exact inside 23 18 3 c W51.SingletonBank03.checked054 (by omega) (by omega)
  by_cases part7 : c<25
  · exact inside 23 21 4 c W51.SingletonBank03.checked055 (by omega) (by omega)
  by_cases part8 : c<29
  · exact inside 23 25 4 c W51.SingletonBank03.checked056 (by omega) (by omega)
  by_cases part9 : c<33
  · exact inside 23 29 4 c W51.SingletonBank03.checked057 (by omega) (by omega)
  by_cases part10 : c<37
  · exact inside 23 33 4 c W51.SingletonBank03.checked058 (by omega) (by omega)
  by_cases part11 : c<41
  · exact inside 23 37 4 c W51.SingletonBank03.checked059 (by omega) (by omega)
  by_cases part12 : c<45
  · exact inside 23 41 4 c W51.SingletonBank03.checked060 (by omega) (by omega)
  exact inside 23 45 2 c W51.SingletonBank03.checked061 (by omega) (by omega)

private theorem period24 (c : Nat) (within : c≤48) : test 24 c=true := by
  by_cases part0 : c<2
  · exact inside 24 0 2 c W51.SingletonBank03.checked062 (by omega) (by omega)
  by_cases part1 : c<4
  · exact inside 24 2 2 c W51.SingletonBank03.checked063 (by omega) (by omega)
  by_cases part2 : c<6
  · exact inside 24 4 2 c W51.SingletonBank03.checked064 (by omega) (by omega)
  by_cases part3 : c<8
  · exact inside 24 6 2 c W51.SingletonBank04.checked065 (by omega) (by omega)
  by_cases part4 : c<10
  · exact inside 24 8 2 c W51.SingletonBank04.checked066 (by omega) (by omega)
  by_cases part5 : c<12
  · exact inside 24 10 2 c W51.SingletonBank04.checked067 (by omega) (by omega)
  by_cases part6 : c<14
  · exact inside 24 12 2 c W51.SingletonBank04.checked068 (by omega) (by omega)
  by_cases part7 : c<16
  · exact inside 24 14 2 c W51.SingletonBank04.checked069 (by omega) (by omega)
  by_cases part8 : c<18
  · exact inside 24 16 2 c W51.SingletonBank04.checked070 (by omega) (by omega)
  by_cases part9 : c<20
  · exact inside 24 18 2 c W51.SingletonBank04.checked071 (by omega) (by omega)
  by_cases part10 : c<22
  · exact inside 24 20 2 c W51.SingletonBank04.checked072 (by omega) (by omega)
  by_cases part11 : c<24
  · exact inside 24 22 2 c W51.SingletonBank04.checked073 (by omega) (by omega)
  by_cases part12 : c<26
  · exact inside 24 24 2 c W51.SingletonBank04.checked074 (by omega) (by omega)
  by_cases part13 : c<28
  · exact inside 24 26 2 c W51.SingletonBank04.checked075 (by omega) (by omega)
  by_cases part14 : c<30
  · exact inside 24 28 2 c W51.SingletonBank04.checked076 (by omega) (by omega)
  by_cases part15 : c<32
  · exact inside 24 30 2 c W51.SingletonBank04.checked077 (by omega) (by omega)
  by_cases part16 : c<34
  · exact inside 24 32 2 c W51.SingletonBank04.checked078 (by omega) (by omega)
  by_cases part17 : c<36
  · exact inside 24 34 2 c W51.SingletonBank05.checked079 (by omega) (by omega)
  by_cases part18 : c<38
  · exact inside 24 36 2 c W51.SingletonBank05.checked080 (by omega) (by omega)
  by_cases part19 : c<40
  · exact inside 24 38 2 c W51.SingletonBank05.checked081 (by omega) (by omega)
  by_cases part20 : c<42
  · exact inside 24 40 2 c W51.SingletonBank05.checked082 (by omega) (by omega)
  by_cases part21 : c<44
  · exact inside 24 42 2 c W51.SingletonBank05.checked083 (by omega) (by omega)
  by_cases part22 : c<46
  · exact inside 24 44 2 c W51.SingletonBank05.checked084 (by omega) (by omega)
  by_cases part23 : c<48
  · exact inside 24 46 2 c W51.SingletonBank05.checked085 (by omega) (by omega)
  exact inside 24 48 1 c W51.SingletonBank05.checked086 (by omega) (by omega)

private theorem period25 (c : Nat) (within : c≤66) : test 25 c=true := by
  by_cases part0 : c<1
  · exact inside 25 0 1 c W51.SingletonBank05.checked087 (by omega) (by omega)
  by_cases part1 : c<2
  · exact inside 25 1 1 c W51.SingletonBank05.checked088 (by omega) (by omega)
  by_cases part2 : c<3
  · exact inside 25 2 1 c W51.SingletonBank05.checked089 (by omega) (by omega)
  by_cases part3 : c<4
  · exact inside 25 3 1 c W51.SingletonBank05.checked090 (by omega) (by omega)
  by_cases part4 : c<5
  · exact inside 25 4 1 c W51.SingletonBank05.checked091 (by omega) (by omega)
  by_cases part5 : c<6
  · exact inside 25 5 1 c W51.SingletonBank05.checked092 (by omega) (by omega)
  by_cases part6 : c<7
  · exact inside 25 6 1 c W51.SingletonBank05.checked093 (by omega) (by omega)
  by_cases part7 : c<8
  · exact inside 25 7 1 c W51.SingletonBank05.checked094 (by omega) (by omega)
  by_cases part8 : c<9
  · exact inside 25 8 1 c W51.SingletonBank05.checked095 (by omega) (by omega)
  by_cases part9 : c<10
  · exact inside 25 9 1 c W51.SingletonBank06.checked096 (by omega) (by omega)
  by_cases part10 : c<11
  · exact inside 25 10 1 c W51.SingletonBank06.checked097 (by omega) (by omega)
  by_cases part11 : c<12
  · exact inside 25 11 1 c W51.SingletonBank06.checked098 (by omega) (by omega)
  by_cases part12 : c<13
  · exact inside 25 12 1 c W51.SingletonBank06.checked099 (by omega) (by omega)
  by_cases part13 : c<14
  · exact inside 25 13 1 c W51.SingletonBank06.checked100 (by omega) (by omega)
  by_cases part14 : c<15
  · exact inside 25 14 1 c W51.SingletonBank06.checked101 (by omega) (by omega)
  by_cases part15 : c<16
  · exact inside 25 15 1 c W51.SingletonBank06.checked102 (by omega) (by omega)
  by_cases part16 : c<17
  · exact inside 25 16 1 c W51.SingletonBank06.checked103 (by omega) (by omega)
  by_cases part17 : c<18
  · exact inside 25 17 1 c W51.SingletonBank06.checked104 (by omega) (by omega)
  by_cases part18 : c<19
  · exact inside 25 18 1 c W51.SingletonBank06.checked105 (by omega) (by omega)
  by_cases part19 : c<20
  · exact inside 25 19 1 c W51.SingletonBank06.checked106 (by omega) (by omega)
  by_cases part20 : c<21
  · exact inside 25 20 1 c W51.SingletonBank06.checked107 (by omega) (by omega)
  by_cases part21 : c<22
  · exact inside 25 21 1 c W51.SingletonBank06.checked108 (by omega) (by omega)
  by_cases part22 : c<23
  · exact inside 25 22 1 c W51.SingletonBank06.checked109 (by omega) (by omega)
  by_cases part23 : c<24
  · exact inside 25 23 1 c W51.SingletonBank06.checked110 (by omega) (by omega)
  by_cases part24 : c<25
  · exact inside 25 24 1 c W51.SingletonBank06.checked111 (by omega) (by omega)
  by_cases part25 : c<26
  · exact inside 25 25 1 c W51.SingletonBank06.checked112 (by omega) (by omega)
  by_cases part26 : c<27
  · exact inside 25 26 1 c W51.SingletonBank06.checked113 (by omega) (by omega)
  by_cases part27 : c<28
  · exact inside 25 27 1 c W51.SingletonBank07.checked114 (by omega) (by omega)
  by_cases part28 : c<29
  · exact inside 25 28 1 c W51.SingletonBank07.checked115 (by omega) (by omega)
  by_cases part29 : c<30
  · exact inside 25 29 1 c W51.SingletonBank07.checked116 (by omega) (by omega)
  by_cases part30 : c<31
  · exact inside 25 30 1 c W51.SingletonBank07.checked117 (by omega) (by omega)
  by_cases part31 : c<32
  · exact inside 25 31 1 c W51.SingletonBank07.checked118 (by omega) (by omega)
  by_cases part32 : c<33
  · exact inside 25 32 1 c W51.SingletonBank07.checked119 (by omega) (by omega)
  by_cases part33 : c<34
  · exact inside 25 33 1 c W51.SingletonBank07.checked120 (by omega) (by omega)
  by_cases part34 : c<35
  · exact inside 25 34 1 c W51.SingletonBank07.checked121 (by omega) (by omega)
  by_cases part35 : c<36
  · exact inside 25 35 1 c W51.SingletonBank07.checked122 (by omega) (by omega)
  by_cases part36 : c<37
  · exact inside 25 36 1 c W51.SingletonBank07.checked123 (by omega) (by omega)
  by_cases part37 : c<38
  · exact inside 25 37 1 c W51.SingletonBank07.checked124 (by omega) (by omega)
  by_cases part38 : c<39
  · exact inside 25 38 1 c W51.SingletonBank07.checked125 (by omega) (by omega)
  by_cases part39 : c<40
  · exact inside 25 39 1 c W51.SingletonBank07.checked126 (by omega) (by omega)
  by_cases part40 : c<41
  · exact inside 25 40 1 c W51.SingletonBank07.checked127 (by omega) (by omega)
  by_cases part41 : c<42
  · exact inside 25 41 1 c W51.SingletonBank07.checked128 (by omega) (by omega)
  by_cases part42 : c<43
  · exact inside 25 42 1 c W51.SingletonBank07.checked129 (by omega) (by omega)
  by_cases part43 : c<44
  · exact inside 25 43 1 c W51.SingletonBank07.checked130 (by omega) (by omega)
  by_cases part44 : c<45
  · exact inside 25 44 1 c W51.SingletonBank07.checked131 (by omega) (by omega)
  by_cases part45 : c<46
  · exact inside 25 45 1 c W51.SingletonBank07.checked132 (by omega) (by omega)
  by_cases part46 : c<47
  · exact inside 25 46 1 c W51.SingletonBank07.checked133 (by omega) (by omega)
  by_cases part47 : c<48
  · exact inside 25 47 1 c W51.SingletonBank08.checked134 (by omega) (by omega)
  by_cases part48 : c<49
  · exact inside 25 48 1 c W51.SingletonBank08.checked135 (by omega) (by omega)
  by_cases part49 : c<50
  · exact inside 25 49 1 c W51.SingletonBank08.checked136 (by omega) (by omega)
  by_cases part50 : c<51
  · exact inside 25 50 1 c W51.SingletonBank08.checked137 (by omega) (by omega)
  by_cases part51 : c<52
  · exact inside 25 51 1 c W51.SingletonBank08.checked138 (by omega) (by omega)
  by_cases part52 : c<53
  · exact inside 25 52 1 c W51.SingletonBank08.checked139 (by omega) (by omega)
  by_cases part53 : c<54
  · exact inside 25 53 1 c W51.SingletonBank08.checked140 (by omega) (by omega)
  by_cases part54 : c<55
  · exact inside 25 54 1 c W51.SingletonBank08.checked141 (by omega) (by omega)
  by_cases part55 : c<56
  · exact inside 25 55 1 c W51.SingletonBank08.checked142 (by omega) (by omega)
  by_cases part56 : c<57
  · exact inside 25 56 1 c W51.SingletonBank08.checked143 (by omega) (by omega)
  by_cases part57 : c<58
  · exact inside 25 57 1 c W51.SingletonBank08.checked144 (by omega) (by omega)
  by_cases part58 : c<59
  · exact inside 25 58 1 c W51.SingletonBank08.checked145 (by omega) (by omega)
  by_cases part59 : c<60
  · exact inside 25 59 1 c W51.SingletonBank08.checked146 (by omega) (by omega)
  by_cases part60 : c<61
  · exact inside 25 60 1 c W51.SingletonBank08.checked147 (by omega) (by omega)
  by_cases part61 : c<62
  · exact inside 25 61 1 c W51.SingletonBank08.checked148 (by omega) (by omega)
  by_cases part62 : c<63
  · exact inside 25 62 1 c W51.SingletonBank08.checked149 (by omega) (by omega)
  by_cases part63 : c<64
  · exact inside 25 63 1 c W51.SingletonBank08.checked150 (by omega) (by omega)
  by_cases part64 : c<65
  · exact inside 25 64 1 c W51.SingletonBank08.checked151 (by omega) (by omega)
  by_cases part65 : c<66
  · exact inside 25 65 1 c W51.SingletonBank08.checked152 (by omega) (by omega)
  exact inside 25 66 1 c W51.SingletonBank08.checked153 (by omega) (by omega)

/-- All positive driver periods at most 25, any singleton position,
any physical western evolution, and the same 211-tick horizon. -/
theorem checked_singletons (p : Nat) (pos : 0<p) (bound : p≤25)
    (w : Nat → Bool) (per : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true)
    (j : Nat) (X : Nat → Nat → Bool) (ex : W51.ForcedHalf.Evolves w X)
    (initial : ∀ i, X 0 i=(2^j : Nat).testBit i) :
    ∃ t, t≤211 ∧ w t=true ∧ X t 0=w (t+1) := by
  apply transfer p pos bound _ w per black j X ex initial
  intro c within
  have casesP : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 ∨ p=19 ∨ p=20 ∨ p=21 ∨ p=22 ∨ p=23 ∨ p=24 ∨ p=25 := by omega
  rcases casesP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact period1 c within
  · exact period2 c within
  · exact period3 c within
  · exact period4 c within
  · exact period5 c within
  · exact period6 c within
  · exact period7 c within
  · exact period8 c within
  · exact period9 c within
  · exact period10 c within
  · exact period11 c within
  · exact period12 c within
  · exact period13 c within
  · exact period14 c within
  · exact period15 c within
  · exact period16 c within
  · exact period17 c within
  · exact period18 c within
  · exact period19 c within
  · exact period20 c within
  · exact period21 c within
  · exact period22 c within
  · exact period23 c within
  · exact period24 c within
  · exact period25 c within

#print axioms checked_singletons
end W51.SingletonPhysical
