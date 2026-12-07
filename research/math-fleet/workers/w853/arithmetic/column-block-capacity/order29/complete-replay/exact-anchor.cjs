'use strict';
function enumerate(n,inner,minor) {
 const b=Array.from({length:n},(_,d)=>d<inner.length?inner[d]:d);
 if(b[0]!==0||b.slice(1).some(v=>!Number.isSafeInteger(v)||v<=0))throw Error('bad reference');
 const P=minor(n,inner);if(P<=0n)throw Error('nonpositive permanent');
 const W=[0n];let calls=1;
 for(let d=1;d<n;d++) {let total=0n;for(let i=0;i<Math.ceil((n-d)/2);i++){
  const v=minor(n,inner,i,i+d);calls++;if(v<=0n)throw Error('nonpositive minor');
  total+=(2*i===n-1-d?1n:2n)*v;}W.push(2n*BigInt(b[d])*total);}
 if(W.reduce((a,c)=>a+c,0n)!==BigInt(n)*P)throw Error('occupancy identity');
 return {n,inner,permanent:String(P),weights:W.map(String),minorCalls:calls};
}
function lower(n,p,ref,basePermanent,logBounds){
 const P=BigInt(ref.permanent),W=ref.weights.map(BigInt),b=Array.from({length:n},(_,d)=>d<ref.inner.length?ref.inner[d]:d);
 if(ref.n!==n||p.length>n-1||new Set(p).size!==p.length||p.some(d=>d<1||d>=n||!Number.isInteger(d)))throw Error('prefix');
 const placed=Array(n).fill(0);p.forEach((d,i)=>{placed[d]=i+1;});
 const free=b.map((_,d)=>d).filter(d=>d&&!placed[d]).sort((d,e)=>W[d]>W[e]?-1:W[d]<W[e]?1:d-e);
 free.forEach((d,i)=>{placed[d]=p.length+1+i;});
 let v=P*logBounds(P,BigInt(basePermanent))[0];
 for(let d=1;d<n;d++)if(placed[d]!==b[d])v+=W[d]*logBounds(BigInt(placed[d]),BigInt(b[d]))[0];
 return v>0n?String(v*1000000000000n/(P*(1n<<70n))):null;
}
module.exports={enumerate,lower};
if(require.main===module){const path=require('node:path'),worker=path.resolve(process.argv[2]),n=Number(process.argv[3]),inner=[0,...process.argv[4].split(',').map(Number)];const minor=require(path.join(worker,'arithmetic/column-block-capacity/sparse-inner-minors.js')).minor;console.log(JSON.stringify(enumerate(n,inner,minor)));}
