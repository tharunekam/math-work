import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block44 : W51.TriplePlanes.blocksOK 10 20 28 704 16=true := by decide +kernel

theorem late44 : W51.TripleLate.range 704 16=true := by decide +kernel

#print axioms late44
#print axioms block44
end W51.TripleCertificates
