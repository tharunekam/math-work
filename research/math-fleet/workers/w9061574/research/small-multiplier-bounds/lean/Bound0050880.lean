import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050880 (j : Fin 96) (h : (50880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50880 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 814097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50890 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4885537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50892 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3257153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50896 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 407177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50898 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 916183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50904 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 916291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50908 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 407273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50910 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 610933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50914 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 407321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50920 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 407369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50922 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3259073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 305563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50928 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3259457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50932 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1222393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 305611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 611293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50950 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1834237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 305719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 305743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50958 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2751787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 611557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50964 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1223161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50970 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5504869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50974 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 407801)⟩
end Erdos203Work.SmallBound
