import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block41 : W51.TriplePlanes.blocksOK 10 20 28 656 16=true := by decide +kernel

theorem late41 : W51.TripleLate.range 656 16=true := by decide +kernel

#print axioms late41
#print axioms block41
end W51.TripleCertificates
