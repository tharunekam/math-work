import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block28 : W51.TriplePlanes.blocksOK 10 20 28 448 16=true := by decide +kernel

theorem late28 : W51.TripleLate.range 448 16=true := by decide +kernel

#print axioms late28
#print axioms block28
end W51.TripleCertificates
