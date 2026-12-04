// Run using node verify.mjs certificates.json
// F_0=0, F_1=1. For each eligible residual R-F_s-c, this checker certifies
// divisibility by an entire selected odd modulus m>1 (including if composite).
// A positive prime divisible by m would be m. Zero possiblePrimeEqualities
// therefore rules out prime residuals at any lift N=R mod M, for this c mod M.
// The other parity gives even residuals, excluded by the odd-prime definition.
import {readFileSync} from "node:fs";
function certifyWheel(w){
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function inverse(a,b){let r0=a,r=b,x0=1n,x=0n;while(r){const k=r0/r;[r0,r]=[r,r0-k*r];[x0,x]=[x,x0-k*x];}if(r0!==1n)throw Error("Moduli must be pairwise coprime");return norm(x0,b);}
 const norm=(a,m)=>(a%m+m)%m;
 if(![0,1].includes(w.parity)||!Number.isSafeInteger(w.period)||w.period<1)throw Error("Invalid parity or period");
 const divisors=w.residues.map(([modulus,residue])=>[BigInt(modulus),BigInt(residue)]);
 let M=2n,R=BigInt(w.parity);
 for(const [m,r]of divisors){if(m<=1n||!(m&1n)||r<0n||r>=m)throw Error("Invalid odd modulus or residue");
 R+=M*norm((r-R)*inverse(M,m),m);M*=m;}
 const chosen=new Set(divisors.map(([m])=>String(m))),hits=new Map(),essential=new Set();
 const counts=w.shifts.map(c=>({shift:c,eligible:0,uncovered:0,possiblePrimeEqualities:0}));
 let a=0n,b=1n;
 for(let s=0;s<w.period;s++){
  for(const row of counts){
   const z=norm(R-a-BigInt(row.shift),M);if(!(z&1n))continue;
   row.eligible++;
   const g=gcd(z,M);let full=hits.get(g);
   if(!full){full=divisors.filter(([m])=>g%m===0n).map(([m])=>String(m));hits.set(g,full);}
   if(full.length===0)row.uncovered++;
   if(full.length===1)essential.add(full[0]);
   if(chosen.has(String(z)))row.possiblePrimeEqualities++;
  }
  [a,b]=[b,(a+b)%M];
 }
 if(a!==0n||b!==1n)throw Error("Period failed");
 return {parity:w.parity,period:w.period,moduli:divisors.length,essential:essential.size,crtModulus:String(M),crtResidue:String(R),rows:counts};
}
const certificates=JSON.parse(readFileSync(process.argv[2],"utf8"));
const receipts=certificates.map(certifyWheel);
if(receipts.some(d=>d.rows.some(r=>r.uncovered||r.possiblePrimeEqualities)))throw Error("Incomplete cover");
process.stdout.write(JSON.stringify(receipts,null,2)+"\n");
