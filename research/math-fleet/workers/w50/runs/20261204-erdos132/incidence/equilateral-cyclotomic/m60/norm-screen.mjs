// A finite replay for positive |j|. The universal exponent cutoff is a separate step.
import assert from "node:assert/strict";
const limit=Number(process.argv[2] ?? 4096);
if (!Number.isSafeInteger(limit)||limit<1||limit>1000000) throw Error("limit must be in [1,1000000]");
const mod=(v,p)=>(v%p+p)%p;
const gcd=(a,b)=>b?gcd(b,a%b):a;
const units=Array.from({length:60},(_,i)=>i).filter(i=>gcd(i,60)===1);
function pow(a,n,p) {
  let b=1;
  for(;n;n=Math.floor(n/2),a=a*a%p) if(n%2) b=b*a%p;
  return b;
}
function field(p) {
  for(let k=2;k*k<=p;k++) assert.notEqual(p%k,0);
  assert.equal((p-1)%60,0);
  let z;
  for(let n=2;n<p;n++) {
    const test=pow(n,(p-1)/60,p);
    if([2,3,5].every(q=>pow(test,60/q,p)!==1)){z=test;break;}
  }
  const v=Array.from({length:60},(_,i)=>pow(z,i,p));
  const root=k=>v[mod(k,60)];
  const gs=units.map(u=>{
    const i=root(15*u), r=mod(1+2*(root(12*u)+root(-12*u)),p);
    const s=mod(root(5*u)+root(-5*u),p);
    return ((1+i)*(r+i*s)%p)*pow(4,p-2,p)%p;
  });
  const all=Array(16).fill(1), phases=Array.from({length:60},(_,k)=>units.map(u=>root(k*u)));
  let normDen=1;
  return {
    next(){for(let h=0;h<16;h++) all[h]=all[h]*gs[h]%p;normDen=normDen*16%p;},
    value(k){let n=normDen;for(let h=0;h<16;h++) n=mod(n*mod(1-phases[k][h]*all[h],p),p);return n;},
  };
}
const fields=[field(65521),field(65761)];
const allowed=new Set([1,...Array.from({length:8},(_,j)=>3**(j+1)),...Array.from({length:4},(_,j)=>5**(j+1))]);
const matches=[];
for(let j=1;j<=limit;j++){
  fields.forEach(f=>f.next());
  for(let k=0;k<60;k++){
    const v=fields[0].value(k);
    if(allowed.has(v)&&fields[1].value(k)===v) matches.push([j,k,v]);
  }
}
console.log(JSON.stringify({limit,moduli:[65521,65761],tested:60*limit,candidate_count:matches.length,candidates:matches},null,2));
