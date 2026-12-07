import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block14 : W51.TriplePlanes.blocksOK 10 20 28 224 16=true := by decide +kernel

theorem late14 : W51.TripleLate.range 224 16=true := by decide +kernel

#print axioms late14
#print axioms block14
end W51.TripleCertificates
