import DenseRightResults
import SpectrumListChecks

namespace Erdos142Interval90.DenseRightSpectrum.Checked
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.DenseRightSpectrum
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def orientedContacts : List (Nat × Nat) :=
  entries.flatMap (fun r => r.contacts.map (fun w => (r.left,w)))

theorem contact_count : orientedContacts.length = 17 := by decide +kernel

theorem contacts_distinct : orientedContacts.Nodup := by decide +kernel

#print axioms contact_count
#print axioms contacts_distinct
end Erdos142Interval90.DenseRightSpectrum.Checked
