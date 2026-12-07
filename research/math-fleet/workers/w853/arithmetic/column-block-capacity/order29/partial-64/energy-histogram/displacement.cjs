'use strict';
function enumerateEnergy(n,maxE,prefix=[]) {
 const N=n-1,full=2**N-1,fixed=new Set(prefix);
 if(n>30||maxE<0||!Number.isInteger(maxE)||prefix.some(d=>!Number.isInteger(d)||d<1||d>N)||fixed.size!==prefix.length)throw Error('invalid input');
 let mask=0,cost=0;prefix.forEach((d,i)=>{mask|=1<<(d-1);cost+=(d-i-1)**2;});
 let layers=new Map(),states=[1],peak=1,arcs=0;const start=Array(maxE+1).fill(0n);if(cost<=maxE)start[cost]=1n;layers.set(mask,start);
 for(let k=prefix.length;k<N;k++){const next=new Map(),suffix=new Map();
  function budget(m){if(suffix.has(m))return suffix.get(m);let j=k+2,e=0;for(let d=1;d<=N;d++)if(!(m&(1<<(d-1)))) {e+=(j-d)**2;j++;}const b=maxE-e;suffix.set(m,b);return b;}
  for(const [m,poly] of layers){for(let d=1;d<=N;d++){const bit=1<<(d-1),inc=(k+1-d)**2;if((m&bit)||inc>maxE)continue;
    const mm=m|bit,b=budget(mm);if(inc>b)continue;let row=next.get(mm);
    for(let e=0;e+inc<=b;e++)if(poly[e]!==0n){if(row===undefined){row=Array(maxE+1).fill(0n);next.set(mm,row);}row[e+inc]+=poly[e];}
    if(row!==undefined)arcs++;
   }}
  layers=next;states.push(layers.size);peak=Math.max(peak,layers.size);
 }
 const out=layers.get(full)||Array(maxE+1).fill(0n);if(out.some((x,e)=>e%2&&x!==0n))throw Error('odd final energy');
 return {n,prefix,maxEnergy:maxE,total:String(out.reduce((a,b)=>a+b,0n)),evenEnergy:out.filter((_,e)=>!(e%2)).map(String),peakStates:peak,layerSizes:states};
}
module.exports={enumerateEnergy};