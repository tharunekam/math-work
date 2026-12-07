import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block33 : W51.TriplePlanes.blocksOK 10 20 28 528 16=true := by decide +kernel

theorem late33 : W51.TripleLate.range 528 16=true := by decide +kernel

#print axioms late33
#print axioms block33
end W51.TripleCertificates
