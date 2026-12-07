"use strict";
// A proof by finite division of the dyadic valuation exclusions at the rank-six 10321 exception.
const X=10321n;
const SMALL=new Set([2,3,5,7,19,31,223,607]);
const MARKS=[10321n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
function prime(n) {
  if (n<2) return false;
  for (let d=2;d*d<=n;d+=d===2?1:2) if (n%d===0) return false;
  return true;
}
function powMod(x,e,m) {
  let b=x%m, v=1n;
  while(e>0n) {
    if (e%2n===1n) v=v*b%m;
    e/=2n;
    b=b*b%m;
  }
  return v;
}
function forbidden(q) { return prime(q)&&q<2223&&!SMALL.has(q); }
function outsideRepeated(p) {
  // The only unknown repeated prime r is 2 modulo 3 and divides 2^3328+1.
  const q=BigInt(p), seed=powMod(2n,3328n,q);
  return !MARKS.includes(q) && (p%3!==2||p<16777217||seed!==q-1n);
}
const rows=[[0,13,"direct",[]],[1,53261521,"simple-forbidden",[457]],[2,17,"direct",[]],[3,577,"direct",[]],[4,799489,"simple-saturated",[5,19]],[5,769,"direct",[]],[6,18433,"simple-forbidden",[13]],[7,257,"direct",[]],[8,19457,"repeat",[]],[12,1146881,"repeat",[]],[14,65537,"repeat",[]],[15,80084993,"repeat",[]],[16,2752513,"simple-chain",[1376257,13]],[18,5767169,"repeat",[]]];

const output=rows.map(([t,p,kind,auxiliary])=>{
  const m=BigInt(p), d=2n**BigInt(t), residue=powMod(X,d,m);
  if(!prime(p)||residue!==m-1n) throw new Error("bad divisor at dyadic index "+t);
  let ok=false;
  if(kind==="direct") ok=forbidden(p);
  if(kind==="repeat") ok=p%3===2 && outsideRepeated(p);
  if(kind==="simple-forbidden")
    ok=outsideRepeated(p) && (p+1)%auxiliary[0]===0 && forbidden(auxiliary[0]);
  if(kind==="simple-saturated") {
    const [s,other]=auxiliary;
    ok=outsideRepeated(p) && s===5 && other===19 && (p+1)%s===0 && (other+1)%s===0;
  }
  if(kind==="simple-chain") {
    const [intermediate,banned]=auxiliary;
    ok=outsideRepeated(p) && prime(intermediate) && outsideRepeated(intermediate) &&
      (p+1)%intermediate===0 && (intermediate+1)%banned===0 && forbidden(banned);
  }
  if(!ok) throw new Error("unsupported obstruction at dyadic index "+t);
  return {dyadicIndex:t,degree:Number(d),prime:p,powerResidue:Number(residue),kind,auxiliary,
    residueMod3:p%3,fixedBinaryResidue:Number(powMod(2n,3328n,m))};
});
const closed = output.map(r=>r.dyadicIndex);
if(!Array.from({length:9},(_,i)=>i).every(t=>closed.includes(t))) throw new Error("missing bootstrap layer");
console.log(JSON.stringify({markedPrime:Number(X),minimalDivisibility:512,closed,output},null,2)); 
