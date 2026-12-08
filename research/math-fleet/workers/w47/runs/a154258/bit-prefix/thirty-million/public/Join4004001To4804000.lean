module

public import Checked4004001
public import Checked4104001
public import Checked4204001
public import Checked4304001
public import Checked4404001
public import Checked4504001
public import Checked4604001
public import Checked4704001

public section
namespace A154258.SegmentedPrimeCover
theorem covers_4004001_4804000 : Covers 196443 4004001 4804000 :=
  (join (b := 4404000) (join (b := 4204000) (join (b := 4104000) B4004001.covers_inputs B4104001.covers_inputs) (join (b := 4304000) B4204001.covers_inputs B4304001.covers_inputs)) (join (b := 4604000) (join (b := 4504000) B4404001.covers_inputs B4504001.covers_inputs) (join (b := 4704000) B4604001.covers_inputs B4704001.covers_inputs)))
#print axioms covers_4004001_4804000
end A154258.SegmentedPrimeCover
