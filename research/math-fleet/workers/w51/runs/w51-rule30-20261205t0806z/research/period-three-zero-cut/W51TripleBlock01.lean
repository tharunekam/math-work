import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block01 : W51.TriplePlanes.blocksOK 10 20 28 16 16=true := by decide +kernel

theorem late01 : W51.TripleLate.range 16 16=true := by decide +kernel

#print axioms late01
#print axioms block01
end W51.TripleCertificates
