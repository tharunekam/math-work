import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block03 : W51.TriplePlanes.blocksOK 10 20 28 48 16=true := by decide +kernel

theorem late03 : W51.TripleLate.range 48 16=true := by decide +kernel

#print axioms late03
#print axioms block03
end W51.TripleCertificates
