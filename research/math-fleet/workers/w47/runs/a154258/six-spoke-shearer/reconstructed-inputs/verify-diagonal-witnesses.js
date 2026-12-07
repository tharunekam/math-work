"use strict";
const {algebra,auditExtension}=require("./verify-cyclotomic-degree.js");
function makeDiagonal(n,ext) {
 const {degree:d}=ext,R=algebra(n,ext.polynomial.map(BigInt));
 let root=R.one,m=1n;
 for(const z of ext.elements){root=R.mul(root,z.element.map(BigInt));m*=BigInt(z.q);}
 const exps=[],conjugates=[];let e=1n;
 for(let j=0;j<d;j++){exps.push(String(e));conjugates.push(R.pow(root,e));e=e*(n%m)%m;}
 if(e!==1n)throw Error("incorrect relative period");
 let cs=[R.one];
 for(const c of conjugates){
  const next=Array.from({length:cs.length+1},()=>Array(d).fill(0n));
  for(let j=0;j<cs.length;j++){const term=R.mul(cs[j],c);
   for(let i=0;i<d;i++){next[j][i]=(next[j][i]-term[i]+n)%n;next[j+1][i]=(next[j+1][i]+cs[j][i])%n;}}
  cs=next;
 }
 if(cs.some(poly=>poly.slice(1).some(x=>x!==0n)))throw Error("Frobenius orbit polynomial does not descend");
 return {degree:d,auxiliary_primes:ext.elements.map(z=>z.q),modulus:String(m),exponents:exps,joint_root:root.map(String),scalar_coefficients:cs.map(z=>String(z[0]))};
}
function auditDiagonal(n,ext,z) {
 auditExtension(n,ext);if(z.degree!==ext.degree)throw Error("stated degree");const d=ext.degree,h=ext.polynomial.map(BigInt),red=v=>(v%n+n)%n;
 function mul(a,b){let c=Array(d).fill(0n);for(let j=d-1;j>=0;j--){const high=c[d-1];c=c.map((_,k)=>red((k?c[k-1]:0n)-high*h[k]+b[j]*a[k]));}return c;}
 const one=Array(d).fill(0n);one[0]=1n;
 function pow(a,k){let p=one;for(const bit of k.toString(2)){p=mul(p,p);if(bit==="1")p=mul(p,a);}return p;}
 const m=ext.elements.reduce((t,a)=>t*BigInt(a.q),1n),root=ext.elements.reduce((a,b)=>mul(a,b.element.map(BigInt)),one);
 if(String(m)!==z.modulus||String(root)!==String(z.joint_root)||String(ext.elements.map(t=>t.q))!==String(z.auxiliary_primes))throw Error("joint witness input");
 const exps=Array.from({length:d},(_,j)=>(n**BigInt(j)%m));
 if(String(exps)!==String(z.exponents))throw Error("joint Frobenius exponents");
 const conj=exps.map(e=>pow(root,e)),acc=[one];for(const y of conj){acc.unshift(Array(d).fill(0n));
  for(let i=0;i<acc.length-1;i++){const term=mul(acc[i+1],y);acc[i]=acc[i].map((c,k)=>red(c-term[k]));}}
 if(acc.some((a,i)=>a.slice(1).some(x=>x!==0n)||String(a[0])!==z.scalar_coefficients[i]))throw Error("scalar coefficient verification");
}

module.exports={makeDiagonal,auditDiagonal};
