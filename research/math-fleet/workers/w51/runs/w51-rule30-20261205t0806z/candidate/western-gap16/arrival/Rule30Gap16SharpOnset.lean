import Rule30Gap16ArrivalTests07
namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

/-- The full 87,867-observation prefix has settled by displacement 29,466. -/
theorem prefix_onset : Prefix 29466 29482 87866 := by
  intro r hr
  by_cases bound0 : r≤21999
  · exact segment 29466 16 87867 0 21999 (by decide) match0 r (by omega) bound0
  by_cases bound1 : r≤38529
  · exact segment 29466 16 87867 22000 38529 (by decide) match1 r (by omega) bound1
  by_cases bound2 : r≤50905
  · exact segment 29466 16 87867 38530 50905 (by decide) match2 r (by omega) bound2
  by_cases bound3 : r≤60145
  · exact segment 29466 16 87867 50906 60145 (by decide) match3 r (by omega) bound3
  by_cases bound4 : r≤67130
  · exact segment 29466 16 87867 60146 67130 (by decide) match4 r (by omega) bound4
  by_cases bound5 : r≤72161
  · exact segment 29466 16 87867 67131 72161 (by decide) match5 r (by omega) bound5
  by_cases bound6 : r≤76009
  · exact segment 29466 16 87867 72162 76009 (by decide) match6 r (by omega) bound6
  by_cases bound7 : r≤78967
  · exact segment 29466 16 87867 76010 78967 (by decide) match7 r (by omega) bound7
  by_cases bound8 : r≤81215
  · exact segment 29466 16 87867 78968 81215 (by decide) match8 r (by omega) bound8
  by_cases bound9 : r≤82955
  · exact segment 29466 16 87867 81216 82955 (by decide) match9 r (by omega) bound9
  by_cases bound10 : r≤84189
  · exact segment 29466 16 87867 82956 84189 (by decide) match10 r (by omega) bound10
  by_cases bound11 : r≤85102
  · exact segment 29466 16 87867 84190 85102 (by decide) match11 r (by omega) bound11
  by_cases bound12 : r≤85820
  · exact segment 29466 16 87867 85103 85820 (by decide) match12 r (by omega) bound12
  by_cases bound13 : r≤86340
  · exact segment 29466 16 87867 85821 86340 (by decide) match13 r (by omega) bound13
  by_cases bound14 : r≤86737
  · exact segment 29466 16 87867 86341 86737 (by decide) match14 r (by omega) bound14
  by_cases bound15 : r≤87029
  · exact segment 29466 16 87867 86738 87029 (by decide) match15 r (by omega) bound15
  by_cases bound16 : r≤87258
  · exact segment 29466 16 87867 87030 87258 (by decide) match16 r (by omega) bound16
  by_cases bound17 : r≤87412
  · exact segment 29466 16 87867 87259 87412 (by decide) match17 r (by omega) bound17
  by_cases bound18 : r≤87517
  · exact segment 29466 16 87867 87413 87517 (by decide) match18 r (by omega) bound18
  by_cases bound19 : r≤87595
  · exact segment 29466 16 87867 87518 87595 (by decide) match19 r (by omega) bound19
  by_cases bound20 : r≤87656
  · exact segment 29466 16 87867 87596 87656 (by decide) match20 r (by omega) bound20
  by_cases bound21 : r≤87712
  · exact segment 29466 16 87867 87657 87712 (by decide) match21 r (by omega) bound21
  by_cases bound22 : r≤87745
  · exact segment 29466 16 87867 87713 87745 (by decide) match22 r (by omega) bound22
  by_cases bound23 : r≤87771
  · exact segment 29466 16 87867 87746 87771 (by decide) match23 r (by omega) bound23
  by_cases bound24 : r≤87796
  · exact segment 29466 16 87867 87772 87796 (by decide) match24 r (by omega) bound24
  by_cases bound25 : r≤87817
  · exact segment 29466 16 87867 87797 87817 (by decide) match25 r (by omega) bound25
  by_cases bound26 : r≤87825
  · exact segment 29466 16 87867 87818 87825 (by decide) match26 r (by omega) bound26
  by_cases bound27 : r≤87829
  · exact segment 29466 16 87867 87826 87829 (by decide) match27 r (by omega) bound27
  by_cases bound28 : r≤87833
  · exact segment 29466 16 87867 87830 87833 (by decide) match28 r (by omega) bound28
  by_cases bound29 : r≤87837
  · exact segment 29466 16 87867 87834 87837 (by decide) match29 r (by omega) bound29
  by_cases bound30 : r≤87839
  · exact segment 29466 16 87867 87838 87839 (by decide) match30 r (by omega) bound30
  by_cases bound31 : r≤87841
  · exact segment 29466 16 87867 87840 87841 (by decide) match31 r (by omega) bound31
  by_cases bound32 : r≤87842
  · exact segment 29466 16 87867 87842 87842 (by decide) match32 r (by omega) bound32
  by_cases bound33 : r≤87845
  · exact segment 29466 16 87867 87843 87845 (by decide) match33 r (by omega) bound33
  by_cases bound34 : r≤87848
  · exact segment 29466 16 87867 87846 87848 (by decide) match34 r (by omega) bound34
  by_cases bound35 : r≤87852
  · exact segment 29466 16 87867 87849 87852 (by decide) match35 r (by omega) bound35
  by_cases bound36 : r≤87858
  · exact segment 29466 16 87867 87853 87858 (by decide) match36 r (by omega) bound36
  exact segment 29466 16 87867 87859 87866 (by decide) match37 r (by omega) hr

/-- A mismatch one displacement earlier makes this onset minimal. -/
theorem sharp_onset (d : Nat) : Prefix d (d+16) 87866 ↔ 29466≤d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro missing
    have shifted := farther h (29465-d)
    have base : d+(29465-d)=29465 := by omega
    have near : d+16+(29465-d)=29481 := by omega
    rw [base,near] at shifted
    exact difference 29465 16 87867 87843 (by decide) predecessor (shifted 87843 (by decide))
  · intro late
    have shifted := farther prefix_onset (d-29466)
    simpa only [show 29466+(d-29466)=d by omega,show 29482+(d-29466)=d+16 by omega] using shifted

#print axioms prefix_onset
#print axioms sharp_onset
end W51.Gap16Packed.ArrivalCertificate
