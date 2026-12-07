import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block34 : W51.TriplePlanes.blocksOK 10 20 28 544 16=true := by decide +kernel

theorem late34 : W51.TripleLate.range 544 16=true := by decide +kernel

#print axioms late34
#print axioms block34
end W51.TripleCertificates
