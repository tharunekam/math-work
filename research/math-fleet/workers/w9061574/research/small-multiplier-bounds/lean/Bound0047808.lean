import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047808 (j : Fin 96) (h : (47808+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47808+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47808 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47812 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 573757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47814 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 765041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47818 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 382553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 286927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47826 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 860887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 286987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 286999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47836 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1148089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47838 6) h)
  · exact ⟨3,6,(by norm_num1 : Nat.Prime 278997049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47844 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 765521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47848 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1148377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 574261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47856 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2297137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47866 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2584819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 574429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47878 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 861823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47880 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 766097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47884 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 383081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47886 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2298577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47892 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 9195457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 574789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47902 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1724509)⟩
end Erdos203Work.SmallBound
