import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020928 (j : Fin 96) (h : (20928+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20928+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 251197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20934 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 251221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20940 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 335057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20944 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 377011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20958 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 377263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20968 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1006513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20970 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 251653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20974 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 167801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20986 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 2686337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20988 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3400219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 125959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20994 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 251941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 252013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21006 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 336113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21016 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1008817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21018 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 504457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21022 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 252277)⟩
end Erdos203Work.SmallBound
