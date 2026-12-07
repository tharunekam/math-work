import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002784 (j : Fin 96) (h : (2784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2784 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 50131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 33469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2796 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 44753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2800 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 22409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2808 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 151687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2818 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 33997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2836 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 22697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2838 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 136273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2842 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 90977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2844 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 34141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 51283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2856 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 51427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 68713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 34429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 34501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 34549)⟩
end Erdos203Work.SmallBound
