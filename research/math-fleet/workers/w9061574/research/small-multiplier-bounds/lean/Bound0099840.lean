import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099840 (j : Fin 96) (h : (99840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99840 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1597457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99844 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 16174891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99850 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1797319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99852 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9585889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1797463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99862 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3595069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99868 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99870 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 25566977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99876 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2397049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99880 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9588577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99882 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6392513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1797967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99906 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1798327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99910 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10790389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99916 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4796017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99922 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5395843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1798723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99930 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1598897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599611)⟩
end Erdos203Work.SmallBound
