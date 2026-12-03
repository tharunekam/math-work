import EndpointScale
import ThreeCertificate

namespace MO121687.Full

/-- The exact integer endpoint checks imply the normalized polynomial endpoint. -/
theorem endpoint_of_checks (n D : ℕ) (w : Array ℕ) (hn : 5≤n)
    (hr : checkRepresentation n D w=true) (hc : MO121687.ThreeCertificate.check n D w=true) :
    Endpoint n := endpoint_of_positive_three n D w hn hr
      (MO121687.ThreeCertificate.numerator_positive hn hc)

end MO121687.Full

#print axioms MO121687.Full.endpoint_of_checks
