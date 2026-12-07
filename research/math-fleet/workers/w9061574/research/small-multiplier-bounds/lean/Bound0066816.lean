import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066816 (j : Fin 96) (h : (66816+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66816+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66822 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6415009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66832 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2138657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66838 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 12833089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66840 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2406277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66850 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2139233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66856 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 534857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1203463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66862 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 401179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66864 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1203571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1604857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 802453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66874 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1605001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1070033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 401287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66882 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 802597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66886 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8561537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66892 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1605433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 535193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 401407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66910 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 802933)⟩
end Erdos203Work.SmallBound
