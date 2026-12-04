/* Reproduce the even progression's two-row exclusion with
   node verify-even.mjs certificate.json > replay.json
   cmp replay.json receipt.json
   No dependencies other than Node.js. The CSV-free JSON records a target parity,
   squarefree odd-prime CRT assignments, the Fibonacci period and the two shifts.
   At each state with an odd residual the gcd must exceed one. If the residual
   were prime it would be one of the modulus primes, which the independent
   residue equality test rules out. A shift congruent to a listed shift modulo
   the full CRT modulus has exactly the same result. This excludes two Catalan
   residue classes; determining other classes requires additional work.
*/
import {readFileSync} from 'node:fs';
function certify(w){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  function inverse(a,b){let r0=a,r=b,x0=1n,x=0n;while(r){const k=r0/r;[r0,r]=[r,r0-k*r];[x0,x]=[x,x0-k*x];}if(r0!==1n)throw Error("Repeated or non-coprime modulus");return (x0%b+b)%b;}
  const sanitize=(a,m)=>(a%m+m)%m;
  const qs=w.residues.map(([p,r])=>[BigInt(p),BigInt(r)]);
  for(const [p,r]of qs){if(p<3n||!(p&1n)||r<0n||r>=p)throw Error("invalid prime or residue");for(let d=3n;d*d<=p;d+=2n)if(p%d===0n)throw Error("nonprime modulus");}
  let M=2n,R=BigInt(w.parity);
  for(const[p,r]of qs){R+=M*sanitize((r-R)*inverse(M,p),p);M*=p;}
  let a=0n,b=1n;const misses=[],exceptions=[],sole=new Set(),targets=new Set(qs.map(([p])=>String(p)));let eligible=0;
  const counts=w.shifts.map(v=>({shift:v,eligible:0,missing:0,equalities:0}));
  for(let s=0;s<w.period;s++){
    for(const row of counts){const res=sanitize(R-a-BigInt(row.shift),M);if(!(res&1n))continue;
      row.eligible++;eligible++;const g=gcd(res,M);
      if(g===1n){row.missing++;misses.push([s,row.shift]);}
      if(targets.has(String(res))){row.equalities++;exceptions.push([s,row.shift,String(res)]);}
      if(targets.has(String(g)))sole.add(String(g));
    }
    [a,b]=[b,(a+b)%M];
  }
  if(a!==0n||b!==1n)throw Error("Period not certified");
  return {oddPrimes:qs.length,crtModulus:String(M),crtResidue:String(R),period:w.period,rows:counts,eligible,missing:misses.length,possibleEqualityTriples:exceptions,primesEssentialForDivisibility:sole.size};
}
const w=JSON.parse(readFileSync(process.argv[2],'utf8'));
if(w.parity!==0||w.period!==10080||JSON.stringify(w.shifts)!=='[1,2]')throw Error('wrong certificate');
const report=certify(w);
if(report.missing||report.possibleEqualityTriples.length)throw Error('proof failed');
process.stdout.write(JSON.stringify(report,null,2)+'\n');
