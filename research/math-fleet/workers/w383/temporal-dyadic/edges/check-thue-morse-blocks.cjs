'use strict';
function check(scale=32,maxQ=24){
 const cells=[1n],poly=[1n],length=(maxQ+1)*scale;
 for(let t=1;t<=length;t++){const a=cells[t-1];cells.push((a<<2n)^((a<<1n)|a))}
 for(let d=1;d<length;d++){const a=poly[d-1];poly.push(a^(a<<1n)^(a<<2n))}
 const bit=(a,i)=>i>=0 && !!((a>>BigInt(i))&1n);
 function odd(q){let s=0;while(q){s^=1;q&=q-1}return s}
 function layer(M,t,j,left){let b=0;for(let d=0;d<M;d++){
   const s=t+M-1-d,r=left?j:2*s-1-j,h=M+t-j-(left?1:2);
   b^=+(bit(poly[d],h)&&bit(cells[s],r)&&bit(cells[s],r+1));
  }return b}
 let qChecks=0,individualComparisons=0,centerChecks=0,changes=0;
 const cache=new Map();
 for(let q=0;q<=maxQ;q++)for(let t=8;t<=scale-8;t++){
  const M=q*scale;
  let boundary=0;
  for(const left of [false,true])for(let j=0;j<3;j++){
   const key=[t,j,left].join(',');
   if(!cache.has(key))cache.set(key,layer(scale,t,j,left));
   const sum=layer(M,t,j,left);boundary^=sum;
   if(sum!==(odd(q)*cache.get(key)))throw Error('shell multiplier');
   individualComparisons++;
  }
  if(boundary!==odd(q))throw Error('three-shell phase');
  qChecks++;
  // Independent direct Duhamel count on strict interior against the actual orbit.
  if(q<=8 && (t-8)%4===0){
   let inner=0;
   for(let d=0;d<M;d++){
    const s=t+M-1-d,a=cells[s];
    for(let j=Math.max(-d,-s+3);j<=Math.min(d,s-4);j++)inner^=+(bit(poly[d],d+j)&&bit(a,s+j)&&bit(a,s+j+1));
   }
   if(+bit(cells[t+M],t+M)!==(+bit(cells[t],t)^odd(q)^inner))throw Error('physical center parity');
   centerChecks++;changes+=inner;
  }
 }
 return {scale,maxQ,offsets:[8,scale-8],qChecks,individualComparisons,centerChecks,observedInteriorOnes:changes};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(check(),null,2));
