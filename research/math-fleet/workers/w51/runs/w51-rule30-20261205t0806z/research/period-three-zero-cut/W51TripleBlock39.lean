import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block39 : W51.TriplePlanes.blocksOK 10 20 28 624 16=true := by decide +kernel

theorem late39 : W51.TripleLate.range 624 16=true := by decide +kernel

#print axioms late39
#print axioms block39
end W51.TripleCertificates
