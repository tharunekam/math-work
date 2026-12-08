// Algebraic slice certificate verifier for the original W842 graph witnesses.
// Original constructions: @ordinarybob and W842 contributors.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function audit(rows) {
 const fail=(ok,msg)=>{if(!ok)throw new Error(msg)};
 const tri=n=>n*(n-1)/2;
 const pair=[[0,1],[0,2],[1,2]];
 const isqrt=n=>{let lo=0n,hi=1n;while(hi*hi<=n)hi*=2n;while(hi-lo>1n){let mid=(lo+hi)/2n;if(mid*mid<=n)lo=mid;else hi=mid;}return lo;};
 const reasons={short:0,below_base:0,constant:0,linear_remainder:0,linear_outside:0,quadratic_gap:0,quadratic_parity:0,quadratic_outside:0};
 let slices=0,prefixes=0,checks=0,formulaChecks=0,maxD=0n;const perGraph=[];
 fail(rows.length===116&&new Set(rows.map(([m,c])=>`${m},${c}`)).size===116,"row count");
 for(const [m,c,a,b,d,code] of rows){
   const dims=[a,b,d],mode=Array.from({length:9},(_,i)=>Math.floor(code/3**i)%3);
   const [i,j,k]=[0,1,2].sort((i,j)=>dims[i]-dims[j]);
   const p=(v)=>{const [x,y,z]=v,vals=[tri(x),x,tri(y),y,tri(z),z,x*y,x*z,y*z];return 1+vals.reduce((sum,n,l)=>sum+(mode[l]===2?n:mode[l]===1&&n>0?1:0),0);};
   fail(p(dims)===c,"total");
   const cap=dims[k],Q=Number(mode[2*k]===2),local={};
   for(let u=0;u<=dims[i];u++)for(let v=0;v<=dims[j];v++){
     const point=[0,0,0];point[i]=u;point[j]=v;
     const f=z=>{point[k]=z;return p(point);};
     let L=Number(mode[2*k+1]===2);
     for(let h=0;h<3;h++){const [l,r]=pair[h];if(mode[6+h]===2){if(l===k)L+=point[r];if(r===k)L+=point[l];}}
     const base=f(2);
     fail(f(0)!==m,"zero");if(cap>=1)fail(f(1)!==m,"one");
     let reason;
     if(cap<2)reason="short";
     else if(m<base)reason="below_base";
     else {
       const delta=m-base,N=cap-2;
       if(Q===0){
         if(L===0){fail(delta!==0,"constant hit");reason="constant";}
         else if(delta%L!==0)reason="linear_remainder";
         else {fail(delta/L>N,"linear hit");reason="linear_outside";}
       } else {
         const K=BigInt(2*L+3),D=K*K+8n*BigInt(delta),s=isqrt(D);
         fail(s*s<=D&&D<(s+1n)*(s+1n),"sqrt bracket");
         if(D>maxD)maxD=D;
         if(s*s!==D)reason="quadratic_gap";
         else if((s-K)%2n!==0n)reason="quadratic_parity";
         else {const t=(s-K)/2n;fail(t<0n||t>BigInt(N),"quadratic hit");reason="quadratic_outside";}
       }
     }
     // Independent exhaustive original spectrum; not part of compressed certificate.
     for(let z=0;z<=cap;z++){
       const actual=f(z);checks++;fail(actual!==m,"exhaustive hit");
       if(z>=2){let t=z-2;fail(2*actual===2*base+2*L*t+Q*t*(t+3),"quadratic identity");formulaChecks++;}
     }
     reasons[reason]++;local[reason]=(local[reason]??0)+1;slices++;
   }
   prefixes+=(a+1)*(b+1)*(d+1);
   perGraph.push({m,c,coordinate:k,Q,capacity:cap,reasons:local});
 }
 fail(prefixes===2474410&&checks===prefixes&&slices===8573,"coverage");
 return {pairs:rows.length,slices,prefixes,exhaustive_checks:checks,quadratic_identity_checks:formulaChecks,largest_discriminant:maxD.toString(),reasons,perGraph};
}
const raw=readFileSync(process.argv[2]);
if(createHash('sha256').update(raw).digest('hex')!=='633f0b4ae65c36bd058d97ed2af0345e7dac53d868333fb5d8e0507cd6e8c8f2')throw Error('wrong original witness bytes');
console.log(JSON.stringify(audit(JSON.parse(raw).graphs),null,2));
