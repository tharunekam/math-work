import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086880 (j : Fin 96) (h : (86880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86880 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4170289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86884 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 695081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1563967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86896 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9384877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86898 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1564183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 347621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1564399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86926 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8344993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 347717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86934 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1043221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86938 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2782049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1043293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86946 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5564609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 347813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86958 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5565377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1043557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86968 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2783009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86970 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3130957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86974 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 695801)⟩
end Erdos203Work.SmallBound
