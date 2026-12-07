import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block59 : W51.TriplePlanes.blocksOK 10 20 28 944 16=true := by decide +kernel

theorem late59 : W51.TripleLate.range 944 16=true := by decide +kernel

#print axioms late59
#print axioms block59
end W51.TripleCertificates
