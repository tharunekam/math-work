import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089856 (j : Fin 96) (h : (89856+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89856+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89856 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1437713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 539167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89862 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3235069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89866 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 718937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89868 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 359477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89872 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2875937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 359501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2157097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89880 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1438097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 539311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 359549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 539347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1078717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89896 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 719177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1078789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 359621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1618399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89914 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1078981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 539503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1079053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1079077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89926 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4316497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89928 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4316593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89932 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2158393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89934 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1438961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1079269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89940 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6475753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89944 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3238021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89946 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3238093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179903)⟩
end Erdos203Work.SmallBound
