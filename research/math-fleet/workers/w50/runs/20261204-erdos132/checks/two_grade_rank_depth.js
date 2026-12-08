// Exact integer replay of the determinant obstruction; no floating arithmetic.
"use strict";
const gram=(a,b,c,d,e,f)=>a*b*c+2n*d*e*f-a*f*f-b*e*e-c*d*d;
const mod=(x,m)=>((x%m)+m)%m;
let factorChecks=0, depthChecks=0, witnessChecks=0;
for(let n=0;n<4096;n++){
  const [s,u,v,w,x,y,z]=Array.from({length:7},(_,i)=>BigInt(((n*(2*i+3)+i*i)%37)-18));
  const D=gram(s*u,s*v,w,s*x,y,z);
  const E=s*(s*u*v*w+2n*x*y*z-u*z*z-v*y*y-s*w*x*x);
  if(D!==E)throw Error("factor identity");
  factorChecks++;
}
const units=[1n,2n,4n,5n];
const low=(a,b)=>(a===0&&b===1)||(a===1&&b===0);
for(let k=0;k<3;k++){
  if(low(k,k))throw Error("self edge");
  const a=k===2?0:2,b=k===0?1:k===1?0:1;
  if(low(k,a)||low(k,b)===low(a,b))throw Error("missing witness");
  witnessChecks++;
  for(let h=1n;h<=6n;h++){
    const m=3n**(h+1n);
    for(const sf of [1n,2n]){
      const s=sf*3n**h;
      for(const u of units)for(const v of units)for(const q of units)
      for(let i=0n;i<4n;i++)for(let j=0n;j<4n;j++)for(let l=0n;l<4n;l++){
        const rad=(color,idx)=>low(color,b)?4n**idx:s*(1n+3n*idx);
        const t=rad(k,i),tq=rad(k,j),tr=rad(a,l);
        const D=gram(2n*s*u,2n*s*v,2n*t,s*(u+v-q),s*u+t-tq,s*v+t-tr);
        if(D%s!==0n)throw Error("division");
        const z=mod(s*v+t-tr,3n), expect=mod(-2n*u*z*z,3n);
        if(mod(D/s,3n)!==expect||expect===0n||mod(D,m)===0n)throw Error("depth obstruction");
        depthChecks++;
      }
    }
  }
}
console.log(JSON.stringify({factorChecks,depthChecks,witnessChecks,failures:0},null,2));
