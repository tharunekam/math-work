import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block54 : W51.TriplePlanes.blocksOK 10 20 28 864 16=true := by decide +kernel

theorem late54 : W51.TripleLate.range 864 16=true := by decide +kernel

#print axioms late54
#print axioms block54
end W51.TripleCertificates
