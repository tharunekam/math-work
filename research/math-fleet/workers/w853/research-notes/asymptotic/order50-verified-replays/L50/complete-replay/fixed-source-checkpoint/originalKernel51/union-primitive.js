"use strict";
const assert=require("node:assert/strict"),U=10000000n,J=1000000000n;
const floor=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ceil=(x,y)=>-floor(-x,y);
function num(x){const v=Number(x);assert(Number.isSafeInteger(v)&&BigInt(v)===x);return v;}
function lower(a,D,BLo,log) {
 const n=a.n,last=n-2,g=a.groups.length,baseEnergy=D.center.reduce((sum,v,d)=>sum+(v-d)**2,0),A=(D.L-baseEnergy)/2;
 const linear=Array(n).fill(0),C=Array.from({length:n},()=>new Float64Array(n));let base=a.base*100;
 const lows=Array(n).fill(0),highs=Array(n).fill(0);
 for(let d=1;d<=last;d++){
  const indicator=Array.from({length:n},(_,i)=>+(i>0&&i<=d)),tri=D.center.slice(1,d+1).reduce((s,x)=>s+x,0);
  lows[d]=Math.max(0,D.lower(indicator)-tri);highs[d]=Math.min(A,D.upper(indicator)-tri);assert(lows[d]<=highs[d]);
 }
 const room=A-lows.reduce((s,t)=>s+t,0);assert(room>=0);
 for(let i=0;i<n;i++)for(let k=0;k<g;k++){
  const b=Array(n).fill(0);for(let j=0;j<n;j++)if(a.seg[j]===k)b[Math.abs(i-j)]+=a.w[j];
  const c=b.reduce((s,x,d)=>s+D.center[d]*x,0),z=a.all[g*i+k],m0=BigInt(z[0]),m1=BigInt(z[1]),L=log(BigInt(c),BigInt(z[2]))[0];
  base+=num(floor(J*(L>=0n?m0:m1)*L,U*(1n<<70n)));
  const bw=BigInt(c),den=U*2n*bw*BigInt(Math.min(c,BLo[i][k])),active=[];
  for(let d=1;d<=last;d++){const v=b[d]-b[d+1];if(v&&highs[d]){
   const x=BigInt(v);active.push([d,x]);linear[d]+=num(floor(J*x*(x>=0n?m0:m1),U*bw));
  }}
  const m=m1*J;for(let h=0;h<active.length;h++){
   const [d,x]=active[h];for(let j=h;j<active.length;j++){
    const [e,y]=active[j],t=num(ceil(m*x*y,den));C[d][e]+=t;if(d!==e)C[e][d]+=t;
   }
  }
 }
 const slope=Array(n).fill(0);
 for(let d=1;d<=last;d++)if(highs[d]){
  let cost=0,left=room;const ord=[];for(let e=1;e<=last;e++){cost+=C[d][e]*lows[e];if(highs[e]>lows[e])ord.push(e);}
  ord.sort((a,b)=>C[d][b]-C[d][a]||a-b);for(const e of ord){if(C[d][e]<=0)break;const z=Math.min(left,highs[e]-lows[e]);cost+=z*C[d][e];left-=z;if(!left)break;}
  assert(Number.isSafeInteger(cost));const ac=Array(n).fill(0);for(let e=last;e>=1;e--)ac[e]=ac[e+1]+C[d][e];const exact=D.upper(ac)-ac.reduce((t,x,e)=>t+x*D.center[e],0);assert(Number.isSafeInteger(exact));slope[d]=linear[d]-Math.min(cost,exact);
 }
 const c=Array(n).fill(0);for(let d=last;d>=1;d--)c[d]=c[d+1]+slope[d];
 const offset=base-c.reduce((s,x,d)=>s+x*D.center[d],0);D.primitiveForm={offset,coeff:c};const result=offset+D.lower(c);
 assert(Number.isSafeInteger(result));return result;
}
module.exports={lower};
