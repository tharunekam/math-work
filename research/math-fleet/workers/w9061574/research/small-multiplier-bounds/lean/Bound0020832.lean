import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020832 (j : Fin 96) (h : (20832+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20832+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20832 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1124983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20836 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 750133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20844 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 3001681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 375283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20856 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 333713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20860 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 667553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 500713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20866 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 375607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20868 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20872 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 500953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 250501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 375967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 250693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20892 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 334289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20902 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 250837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20908 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 501817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 376399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20914 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 376471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20916 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1129519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20920 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20926 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 376687)⟩
end Erdos203Work.SmallBound
