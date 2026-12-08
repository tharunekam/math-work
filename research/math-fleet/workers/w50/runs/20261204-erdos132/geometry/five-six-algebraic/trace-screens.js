'use strict';
function realTraceCandidate(coeff,limit=22) {
 const h=coeff.map(BigInt),d=h.length-1,B=[[1n]];
 for(let i=1;i<=d;i++){const v=[1n];for(let k=1;k<i;k++)v[k]=B[i-1][k-1]+B[i-1][k];v.push(1n);B.push(v);}
 let fact=1n;for(let k=2;k<=d;k++)fact*=BigInt(k);
 const a=[];for(let k=0;k<=d;k++){let z=0n;for(let j=k;j<=d;j++)z+=h[j]*B[j][k]*(-2n)**BigInt(j-k);a.push(z*(4n**BigInt(k)));}
 const b=[];for(let j=0;j<=d;j++){let z=0n;for(let k=0;k<=j;k++)z+=a[k]*B[j][k]*(fact/B[d][k]);b.push(z);}
 function visit(v,depth){if(!v[0]||!v[d]||(v[0]<0n)!==(v[d]<0n))return true;if(v.every(x=>x>=0n)||v.every(x=>x<=0n))return false;if(depth===limit)return true;
  const left=[],right=[];let w=v;for(let i=0;i<=d;i++){left.push(w[0]<<BigInt(d-i));right[d-i]=w.at(-1)<<BigInt(d-i);w=w.slice(0,-1).map((t,j)=>t+w[j+1]);}return visit(left,depth+1)||visit(right,depth+1);}
 return visit(b,0);
}
function filterTraces(polys,screens,primeAlgebra) {
 const excluded=new Map(),real=[],fields=screens.map(S=>{const K=primeAlgebra(S.prime);return {p:S.prime,t:S.rows.filter(z=>!z.possible).map(r=>[r.u,K.red(r.u+K.inv(r.u))])};});
 for(const row of polys){const h=row.map(String),key=h.join(',');if(['-2,1','2,1','1,1'].includes(key)){excluded.set(key,'degenerate internal chords');continue;}
  if(!realTraceCandidate(h)){excluded.set(key,'outside real trace interval');continue;}
  let witness=null;
  for(const {p,t} of fields){const hp=h.map(v=>Number((BigInt(v)%BigInt(p)+BigInt(p))%BigInt(p)));for(const [u,x] of t){let z=0;for(let j=h.length-1;j>=0;j--)z=(z*x+hp[j])%p;if(!z){witness=[p,u];break;}}if(witness)break;}
  if(witness)excluded.set(key,witness);else real.push(h);}
 return {excluded,real};
}
module.exports={realTraceCandidate,filterTraces};
