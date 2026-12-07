import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block45 : W51.TriplePlanes.blocksOK 10 20 28 720 16=true := by decide +kernel

theorem late45 : W51.TripleLate.range 720 16=true := by decide +kernel

#print axioms late45
#print axioms block45
end W51.TripleCertificates
