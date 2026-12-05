"use strict";
// Check every six-step ordinary and sign-quotiented Fibonacci orbit up to
// the given prime bound. Each state is the ordered consecutive Fibonacci pair.
function audit(bound) {
  const primes = [];
  for (let p = 3; p <= bound; p += 2) {
    if (!primes.some(q => q*q <= p && p%q === 0)) primes.push(p);
  }
  let phases = 0, ordinaryStates = 0, signedStates = 0;
  let maxOrdinaryFiber = 0, maxSquaredFiber = 0, equalPeriod = 0, halfPeriod = 0;
  for (const p of primes) {
    const key = (x,y) => x*p+y;
    const signKey = (x,y) => Math.min(key(x,y), key((p-x)%p,(p-y)%p));
    let a=0,b=1;
    for (let phase=0;phase<6;phase++) {
      const counts = new Map(), squares = new Map(), signs = new Set();
      let x=a,y=b,T=0;
      do {
        if ((y*y-x*y-x*x - (phase%2 ? -1 : 1))%p !== 0) throw Error("Cassini");
        counts.set(x, (counts.get(x)||0)+1);
        const sk=signKey(x,y);
        if (!signs.has(sk)) {
          signs.add(sk);
          const w=x*x%p;
          squares.set(w,(squares.get(w)||0)+1);
        }
        for(let j=0;j<6;j++) [x,y]=[y,(x+y)%p];
        T++;
      } while(x!==a || y!==b);
      if (T===signs.size) equalPeriod++; else if(T===2*signs.size) halfPeriod++; else throw Error("sign quotient");
      const mo=Math.max(...counts.values()), ms=Math.max(...squares.values());
      if (mo>2 || ms>2) throw Error("fiber");
      maxOrdinaryFiber=Math.max(maxOrdinaryFiber,mo);maxSquaredFiber=Math.max(maxSquaredFiber,ms);
      ordinaryStates+=T; signedStates+=signs.size; phases++;
      [a,b]=[b,(a+b)%p];
    }
  }
  return {prime_bound:bound,odd_primes:primes.length,phases,ordinary_states:ordinaryStates,signed_states:signedStates,
    max_ordinary_fiber:maxOrdinaryFiber,max_squared_fiber:maxSquaredFiber,
    equal_period_phases:equalPeriod,half_period_phases:halfPeriod};
}
if (typeof module !== "undefined") console.log(JSON.stringify(audit(Number(process.argv[2]||5000))));
