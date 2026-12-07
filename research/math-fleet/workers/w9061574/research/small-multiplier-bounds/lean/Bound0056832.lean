import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056832 (j : Fin 96) (h : (56832+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56832+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1023067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 682069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56844 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 682141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56848 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2728753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56850 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2046637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56854 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1023391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56856 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1364569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 227453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56868 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1023643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56872 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1364953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 227501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56892 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2048149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56896 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 455177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 227597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56902 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2048509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56904 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2048581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56910 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 682933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56916 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1366009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56920 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 227693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56926 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2732497)⟩
end Erdos203Work.SmallBound
