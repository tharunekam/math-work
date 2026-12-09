module

public import CertifiedRange
import Checked9704001
import Checked9804001
import Checked9904001
import Checked10004001
import Checked10104001
import Checked10204001
import Checked10304001
import Checked10404001

public section
namespace A154258.SegmentedPrimeCover
theorem range_9704001_10504000 : Covers 196443 9704001 10504000 :=
  (join (b := 10104000) (join (b := 9904000) (join (b := 9804000) B9704001.covers_inputs B9804001.covers_inputs) (join (b := 10004000) B9904001.covers_inputs B10004001.covers_inputs)) (join (b := 10304000) (join (b := 10204000) B10104001.covers_inputs B10204001.covers_inputs) (join (b := 10404000) B10304001.covers_inputs B10404001.covers_inputs)))
#print axioms range_9704001_10504000
end A154258.SegmentedPrimeCover
