import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block19 : W51.TriplePlanes.blocksOK 10 20 28 304 16=true := by decide +kernel

theorem late19 : W51.TripleLate.range 304 16=true := by decide +kernel

#print axioms late19
#print axioms block19
end W51.TripleCertificates
