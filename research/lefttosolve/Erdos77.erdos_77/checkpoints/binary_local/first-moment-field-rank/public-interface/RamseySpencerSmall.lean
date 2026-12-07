module
prelude
public import RamseySpencerPage00
public import RamseySpencerPage01
public import RamseySpencerPage02
public import RamseySpencerPage03
public import RamseySpencerPage04
public import RamseySpencerPage05
public import RamseySpencerPage06
public import RamseySpencerPage07
public import RamseySpencerPage08
public import RamseySpencerPage09
public import RamseySpencerPage10
public import RamseySpencerPage11
public import RamseySpencerPage12
public import RamseySpencerPage13
public import RamseySpencerPage14
public import RamseySpencerPage15

public section

namespace Erdos77RamseyEntropy

theorem spencer_small_certified (k : Nat) (lower : 2≤k) (upper : k<248) : spencerFiniteCert k=true := by
  by_cases h00 : k<18
  · have h := spencer_page_00 ⟨k-2,by omega⟩
    simpa only [show 2+(k-2)=k by omega] using h
  by_cases h01 : k<34
  · have h := spencer_page_01 ⟨k-18,by omega⟩
    simpa only [show 18+(k-18)=k by omega] using h
  by_cases h02 : k<50
  · have h := spencer_page_02 ⟨k-34,by omega⟩
    simpa only [show 34+(k-34)=k by omega] using h
  by_cases h03 : k<66
  · have h := spencer_page_03 ⟨k-50,by omega⟩
    simpa only [show 50+(k-50)=k by omega] using h
  by_cases h04 : k<82
  · have h := spencer_page_04 ⟨k-66,by omega⟩
    simpa only [show 66+(k-66)=k by omega] using h
  by_cases h05 : k<98
  · have h := spencer_page_05 ⟨k-82,by omega⟩
    simpa only [show 82+(k-82)=k by omega] using h
  by_cases h06 : k<114
  · have h := spencer_page_06 ⟨k-98,by omega⟩
    simpa only [show 98+(k-98)=k by omega] using h
  by_cases h07 : k<130
  · have h := spencer_page_07 ⟨k-114,by omega⟩
    simpa only [show 114+(k-114)=k by omega] using h
  by_cases h08 : k<146
  · have h := spencer_page_08 ⟨k-130,by omega⟩
    simpa only [show 130+(k-130)=k by omega] using h
  by_cases h09 : k<162
  · have h := spencer_page_09 ⟨k-146,by omega⟩
    simpa only [show 146+(k-146)=k by omega] using h
  by_cases h10 : k<178
  · have h := spencer_page_10 ⟨k-162,by omega⟩
    simpa only [show 162+(k-162)=k by omega] using h
  by_cases h11 : k<194
  · have h := spencer_page_11 ⟨k-178,by omega⟩
    simpa only [show 178+(k-178)=k by omega] using h
  by_cases h12 : k<210
  · have h := spencer_page_12 ⟨k-194,by omega⟩
    simpa only [show 194+(k-194)=k by omega] using h
  by_cases h13 : k<226
  · have h := spencer_page_13 ⟨k-210,by omega⟩
    simpa only [show 210+(k-210)=k by omega] using h
  by_cases h14 : k<242
  · have h := spencer_page_14 ⟨k-226,by omega⟩
    simpa only [show 226+(k-226)=k by omega] using h
  have h := spencer_page_15 ⟨k-242,by omega⟩
  simpa only [show 242+(k-242)=k by omega] using h

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_small_certified
