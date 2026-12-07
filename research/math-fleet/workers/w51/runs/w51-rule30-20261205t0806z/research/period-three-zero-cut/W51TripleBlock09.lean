import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block09 : W51.TriplePlanes.blocksOK 10 20 28 144 16=true := by decide +kernel

theorem late09 : W51.TripleLate.range 144 16=true := by decide +kernel

#print axioms late09
#print axioms block09
end W51.TripleCertificates
