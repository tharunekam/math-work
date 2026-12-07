import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block46 : W51.TriplePlanes.blocksOK 10 20 28 736 16=true := by decide +kernel

theorem late46 : W51.TripleLate.range 736 16=true := by decide +kernel

#print axioms late46
#print axioms block46
end W51.TripleCertificates
