"use strict";
const {gaussianPolynomial,algebra}=require("./verify-cyclotomic-extension.js");
function periodAutomorphism(n,d,s,root){
 const mod=v=>(v%n+n)%n;
 const powers=[1];for(let i=1;i<s-1;i++)powers.push(powers[i-1]*root%s);
 const shift=powers.indexOf(Number(n%BigInt(s)))%d;
 if(shift<0)throw Error("conductor and modulus not coprime");
 const H=powers.filter((_,i)=>i%d===0);
 let a=Array(s).fill(0n);a[0]=1n;const cols=[];
 for(let k=0;k<d;k++){cols.push(Array.from({length:d},(_,i)=>a[powers[i]]-a[0]));const b=Array(s).fill(0n);
  for(let j=0;j<s;j++)if(a[j])for(const t of H)b[(j+t)%s]+=a[j];a=b;}
 const mat=Array.from({length:d},(_,i)=>[...cols.map(c=>mod(c[i])),...cols.map(c=>mod(c[(i-shift+d)%d]))]);
 function inv(x){let u=1n,v=0n,p=n;while(p){let q=x/p;[x,p]=[p,x%p];[u,v]=[v,u-q*v];}if(x!==1n)throw Error("basis denominator factor "+x);return mod(u);}
 for(let j=0;j<d;j++){let k=j;while(k<d&&mat[k][j]===0n)k++;if(k===d)throw Error("singular period basis");[mat[k],mat[j]]=[mat[j],mat[k]];
  const t=inv(mat[j][j]);for(let i=j;i<2*d;i++)mat[j][i]=mat[j][i]*t%n;
  for(let l=0;l<d;l++)if(l!==j&&mat[l][j]){const z=mat[l][j];for(let i=j;i<2*d;i++)mat[l][i]=mod(mat[l][i]-z*mat[j][i]);}
 }
 const body=mat.map(row=>row.slice(d));return v=>body.map(row=>mod(row.reduce((z,c,i)=>z+c*v[i],0n)));
}
function fastPeriodExtension(n,d,primes){
 const h=gaussianPolynomial(d,n),alg=algebra(n,h.polynomial.map(BigInt)),sigma=periodAutomorphism(n,d,h.s,h.root),R=primes.reduce((a,q)=>a*BigInt(q),1n),t=n/R,r=n%R;
 const base=Array(d).fill(0n);base[1]=1n;
 if(String(sigma(base))!==String(alg.pow(base,n)))throw Error("period Frobenius image mismatch");
 const digits=[];let carry=1n;for(let i=0;i<d;i++){digits.push([carry,carry*r/R]);carry=carry*r%R;}
 if(carry!==1n)throw Error("order does not divide N^d-1");
 const pending=new Set(primes),elements=[];
 for(let seed=1;seed<=16&&pending.size;seed++){
  const a=base.slice();a[0]=BigInt(seed);const g=alg.pow(a,t);
  let gamma=alg.one;for(const [v,k] of digits){gamma=sigma(gamma);gamma=alg.mul(gamma,alg.mul(alg.pow(g,v),alg.pow(a,k)));}
  for(const q of pending){const b=alg.pow(gamma,R/BigInt(q));if(alg.geometric(b,BigInt(q)).some(x=>x!==0n))continue;elements.push({q,seed,element:b.map(String)});pending.delete(q);}
 }
 if(pending.size)throw Error("unresolved period elements "+[...pending]);return {degree:d,...h,elements};
}

module.exports={periodAutomorphism,fastPeriodExtension};
