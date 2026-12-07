import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block29 : W51.TriplePlanes.blocksOK 10 20 28 464 16=true := by decide +kernel

theorem late29 : W51.TripleLate.range 464 16=true := by decide +kernel

#print axioms late29
#print axioms block29
end W51.TripleCertificates
