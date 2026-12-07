import {firstPrime, largePowerThree, inverse} from './make_boundary_examples.mjs';

export function makeR1(k) {
  if(!Number.isInteger(k)||k<1||k>200)throw Error("choose a precision from 1 to 200");
  const m=10n**BigInt(k);
  // Select an exact admissible digit count of the registered H1.
  const d=136+199*Math.max(0,Math.ceil((4*k+38-136)/199));
  const scale=10n**BigInt(d),num=740n*scale+1n;
  if(num%2391n)throw Error("registered progression divisibility");
  const Q=num/2391n;
  const [F,e]=largePowerThree(Q),rr=inverse(2391n,m),
    residue=1n+F*((((rr-1n)*inverse(F,m))%m+m)%m);
  // Q itself is permitted.  A successful primality proof there solves R1.H1.
  const [q,cert]=firstPrime(Q,Q+Q/(10000000n*m),residue,F*m,F,e);
  const N=2401n*q,C=740n*scale+10n*q+1n,ns=String(N),cs=String(C);
  if(cs!=="74"+q+"1"||ns.length!==cs.length||ns.slice(0,k)!==cs.slice(0,k)||ns.slice(-k)!==cs.slice(-k))throw Error("invalid boundary");
  return {k,d,t:(d-136)/199,q:cert,n:ns,code:cs,difference:String(N-C),prime_distance_from_exact:String(q-Q),fixed:N===C};
}

if(import.meta.url===new URL(process.argv[1], 'file:').href)
  console.log(JSON.stringify([1,6,12,25,50,100].map(makeR1),null,2));
