import PrefixPilotCore

namespace WilsonPrefixCertificate

structure Entry where
  primes : List Nat
  values : List Nat
  lower : Nat

def Entry.coeff (e : Entry) (p : Nat) : Nat := e.values.getD (e.primes.idxOf p) 0

def Entry.check (e : Entry) (k U tail : Nat) (permitted trial : List Nat) : Bool :=
  let D := e.primes.prod
  let c := e.coeff
  let cut := e.primes.length/2
  decide e.primes.Nodup &&
  e.primes.all (fun p => decide (p∈permitted)) &&
  decide (U<D) &&
  decide ((e.lower-1)*e.lower<D*tail) &&
  e.primes.all (fun p => decide (p∣c p+1)) &&
  e.primes.all (fun p => e.primes.all (fun q => decide (q≠p → p∣c q))) &&
  WilsonPrefixKernel.check k e.lower U D
    ((e.primes.take cut).map c) ((e.primes.drop cut).map c) trial

end WilsonPrefixCertificate
#print "W9061635_GENERIC_AUDIT_dcf809b004b272e85c18ef8352b312de"
