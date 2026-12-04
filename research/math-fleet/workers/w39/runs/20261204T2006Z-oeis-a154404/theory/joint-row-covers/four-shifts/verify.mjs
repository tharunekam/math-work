// Run using node verify.mjs certificates.json
// F_0=0, F_1=1. For each eligible residual R-F_s-c, this checker certifies
// divisibility by an entire selected odd modulus m>1 (including if composite).
// A positive prime divisible by m would be m. Zero possiblePrimeEqualities
// therefore rules out prime residuals at any lift N=R mod M, for this c mod M.
// The other parity gives even residuals, excluded by the odd-prime definition.
import {readFileSync} from "node:fs";
function verify(w){
 function norm(x,m){return (x%m+m)%m;}
 function inverse(a,b){let r=a,t=b,u=1n,v=0n;while(t){const h=r/t;[r,t]=[t,r-h*t];[u,v]=[v,u-h*v];}if(r!==1n)throw Error("Moduli must be pairwise coprime");return norm(u,b);}
 if(![0,1].includes(w.parity)||!Number.isSafeInteger(w.period)||w.period<1)throw Error("Invalid parity or period");
 const qs=w.residues.map(([m,r])=>[BigInt(m),BigInt(r)]);let M=2n,R=BigInt(w.parity);
 const rows=w.shifts.map(shift=>({shift,eligible:0,uncovered:0,possiblePrimeEqualities:0}));
 const count=rows.map(()=>new Uint16Array(w.period)),owner=rows.map(()=>new Int32Array(w.period));
 for(let j=0;j<qs.length;j++){
  const [m,r]=qs[j];if(m<=1n||!(m&1n)||r<0n||r>=m)throw Error("Invalid odd modulus or residue");
  R+=M*norm((r-R)*inverse(M,m),m);M*=m;
  const target=w.shifts.map(c=>norm(r-BigInt(c),m));let a=0n,b=1n;
  for(let s=0;s<w.period;s++){for(let k=0;k<rows.length;k++)if(a===target[k]){count[k][s]++;owner[k][s]=j;}
   const z=a+b;a=b;b=z<m?z:z-m;}
  if(a!==0n||b!==1n)throw Error("Invalid modular period");
 }
 const eq=rows.map(row=>new Set(qs.map(([m])=>norm(R-BigInt(row.shift)-m,M))));
 let a=0n,b=1n;const essential=new Set();
 for(let s=0;s<w.period;s++){
  for(let k=0;k<rows.length;k++){const row=rows[k];if(((R-a-BigInt(row.shift))&1n)===0n)continue;
   row.eligible++;if(!count[k][s])row.uncovered++;if(count[k][s]===1)essential.add(owner[k][s]);
   if(eq[k].has(a))row.possiblePrimeEqualities++;}
  const z=a+b;a=b;b=z<M?z:z-M;
 }
 if(a!==0n||b!==1n)throw Error("Invalid full period");
 return {parity:w.parity,period:w.period,moduli:qs.length,essential:essential.size,crtModulus:String(M),crtResidue:String(R),rows};
}
const certificates=JSON.parse(readFileSync(process.argv[2],"utf8"));
const receipts=certificates.map(verify);
if(receipts.some(d=>d.rows.some(r=>r.uncovered||r.possiblePrimeEqualities)))throw Error("Incomplete cover");
process.stdout.write(JSON.stringify(receipts,null,2)+"\n");
