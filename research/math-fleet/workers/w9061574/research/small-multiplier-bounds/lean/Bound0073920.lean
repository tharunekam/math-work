import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073920 (j : Fin 96) (h : (73920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73920 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1182737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73932 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5323177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1330867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 887269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73944 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1183121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73948 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1774777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73950 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1331119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73956 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1331227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 887533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73966 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2662813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73972 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1775353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 887749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73980 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1183697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73984 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 591881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73990 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2663677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 887989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74002 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2368097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 888061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 592073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 888133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74014 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 592121)⟩
end Erdos203Work.SmallBound
