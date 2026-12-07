import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block12 : W51.TriplePlanes.blocksOK 10 20 28 192 16=true := by decide +kernel

theorem late12 : W51.TripleLate.range 192 16=true := by decide +kernel

#print axioms late12
#print axioms block12
end W51.TripleCertificates
