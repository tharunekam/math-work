import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002880 (j : Fin 96) (h : (2880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2880 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 51859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2884 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 23081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2908 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 52363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2916 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 70009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2920 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2926 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 23417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2934 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 35221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2940 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 47057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2944 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 23561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2956 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 70969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 35509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17851)⟩
end Erdos203Work.SmallBound
