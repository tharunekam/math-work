import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085920 (j : Fin 96) (h : (85920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1031053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85926 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85932 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1374929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85936 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3093733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85938 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1546903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85942 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2750177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85944 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2062681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85948 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 687593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1031413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85954 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 687641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85962 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3094669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 515803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85968 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1031629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85972 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85978 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2063497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 515887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85984 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 24763681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 515923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85990 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1547839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85992 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2063833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85996 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 687977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86002 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3096109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 688073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86010 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8257057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172031)⟩
end Erdos203Work.SmallBound
