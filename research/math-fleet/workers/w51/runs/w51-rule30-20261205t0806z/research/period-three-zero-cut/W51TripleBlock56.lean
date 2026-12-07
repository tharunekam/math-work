import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block56 : W51.TriplePlanes.blocksOK 10 20 28 896 16=true := by decide +kernel

theorem late56 : W51.TripleLate.range 896 16=true := by decide +kernel

#print axioms late56
#print axioms block56
end W51.TripleCertificates
