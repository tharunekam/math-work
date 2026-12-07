import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block50 : W51.TriplePlanes.blocksOK 10 20 28 800 16=true := by decide +kernel

theorem late50 : W51.TripleLate.range 800 16=true := by decide +kernel

#print axioms late50
#print axioms block50
end W51.TripleCertificates
