import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block49 : W51.TriplePlanes.blocksOK 10 20 28 784 16=true := by decide +kernel

theorem late49 : W51.TripleLate.range 784 16=true := by decide +kernel

#print axioms late49
#print axioms block49
end W51.TripleCertificates
