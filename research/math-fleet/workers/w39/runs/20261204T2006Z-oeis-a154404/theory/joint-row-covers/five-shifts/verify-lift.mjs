// node verify-lift.mjs certificate.json
// Validates the full progression with proper odd divisors even for composite moduli.
// The base modulus test excludes the possibility that a positive prime residual
// equalled its assigned divisor on any target in the final CRT progression.
import {readFileSync} from "node:fs";
function fastFibMod(n,m){let a=0n,b=1n;for(const bit of n.toString(2)){const h=a*((b<<1n)-a)%m,i=(a*a+b*b)%m;if(bit==='0'){a=h<0n?h+m:h;b=i;}else{a=i;b=(h+i)%m;if(b<0n)b+=m;}}return[a,b];}
function baseCRT(res,parity){function norm(x,m){return(x%m+m)%m;}let M=2n,R=BigInt(parity);for(const[ss,rr]of res){const m=BigInt(ss),r=BigInt(rr);let a=M,b=m,u=1n,v=0n;while(b){const h=a/b;[a,b]=[b,a%b];[u,v]=[v,u-h*v];}if(a!==1n)throw Error("incompatible moduli");R+=M*norm((r-R)*u,m);M*=m;}return [M,R];}
function verifyLift(cert) {
 const base=cert.base;
 const per=base.period,shifts=base.shifts,parity=base.parity;
 const [M,R]=baseCRT(base.residues,parity),oldPrimes=base.residues.map(([q])=>BigInt(q));
 const count=shifts.map(()=>new Uint8Array(per));
 for(const [qm,rm]of base.residues){
  const q=BigInt(qm),r=BigInt(rm),wanted=shifts.map(c=>(r-BigInt(c)%q+q)%q);
  let a=0n,b=1n;for(let s=0;s<per;s++){for(let j=0;j<shifts.length;j++)if(a===wanted[j])count[j][s]=1;[a,b]=[b,(a+b)%q];}
  if(a||b!==1n)throw Error("Base period");
 }
 const oldSet=new Set(oldPrimes),holes=new Map();let eligible=0,avoid=0;
 let fa=0n,fb=1n;
 for(let j=0;j<per;j++){
  for(let i=0;i<shifts.length;i++){const c=shifts[i],z=((R-fa-BigInt(c))%M+M)%M;if(!(z&1n))continue;eligible++;
   if(count[i][j]){if(oldSet.has(z))throw Error("Old prime equality");}
   else holes.set([j,c].join(","),z);}
  [fa,fb]=[fb,(fa+fb)%M];
 }
 if(fa||fb!==1n)throw Error("Old CRT period");
 const added=[],groups=[],nbase=holes.size,covered=new Set();let periodMultiplier=1;
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 for(const group of cert.groups){
  const k=group.k;periodMultiplier=periodMultiplier/gcd(periodMultiplier,k)*k;
  const rules=group.moduli.map(m=>{
   const q=BigInt(m.modulus),r=BigInt(m.residue),d=m.rank,t=d*(d%2?4:2);
   if(q<=1n||!(q&1n)||r<0n||r>=q||per*k%t)throw Error("Invalid extension modulus or period");
   const [a,b]=fastFibMod(t,q);if(a||b!==1n)throw Error("Extension period");
   if((fastFibMod(m.index,q)[0]+BigInt(m.shift))%q!==r)throw Error("Extension residue");
   added.push([m.modulus,m.residue]);return {q,t,index:m.index,c:m.shift};
  });
  for(const [j,c]of group.closed){
   const key=[j,c].join(",");if(!holes.has(key)||covered.has(key))throw Error("Wrong base hole");
   const z=holes.get(key);
   for(let h=0;h<k;h++){
    const s=j+per*h;
    const rule=rules.find(v=>v.c===c&&(s-v.index)%v.t===0&&v.q%M!==z);
    if(!rule)throw Error("Missing lift or possible prime equality "+[j,c,k,h]);
    avoid++;
   }
   covered.add(key);
  }
  groups.push({lift:k,addedModuli:rules.length,closedBaseCells:group.closed.length});
 }
 if(covered.size!==nbase)throw Error("Remaining base holes");
 const [full,Rfull]=baseCRT(base.residues.concat(added),parity);
 return {shifts,parity,basePeriod:per,baseEligibleCells:eligible,initialUncovered:nbase,groups,
  checkedNewLifts:avoid,uncovered:0,possiblePrimeEqualities:0,fullPeriod:periodMultiplier*per,
  oldOddModuli:base.residues.length,addedOddModuli:added.length,modulusDecimalDigits:String(full).length,
  modulusBits:full.toString(2).length,leastNonnegativeResidueDecimalDigits:String(Rfull).length};
}
process.stdout.write(JSON.stringify(verifyLift(JSON.parse(readFileSync(process.argv[2],"utf8"))),null,2)+"\n");
