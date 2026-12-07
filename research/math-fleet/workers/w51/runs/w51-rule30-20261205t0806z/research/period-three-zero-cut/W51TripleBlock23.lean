import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block23 : W51.TriplePlanes.blocksOK 10 20 28 368 16=true := by decide +kernel

theorem late23 : W51.TripleLate.range 368 16=true := by decide +kernel

#print axioms late23
#print axioms block23
end W51.TripleCertificates
