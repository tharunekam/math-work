'use strict';
function run(K=16){
 const L=2**K, c=new Uint8Array(L);let row=1n;
 for(let t=0;t<L;t++){c[t]=Number((row>>BigInt(t))&1n);row=(row<<2n)^((row<<1n)|row)}
 const result=[];
 for(const N of [32,64,128,256,512,1024]){
  const Q=L/N;let mismatch=0,bp=0,wp=0,eligible=0,unpaired=0;
  let fiberEnergy=0,maxFiberDiscrepancy=0;
  for(let t=8;t<=N-8;t++){let signed=0;for(let b=0;b<Q;b++)signed+=2*c[b*N+t]-1;
   fiberEnergy+=signed*signed;maxFiberDiscrepancy=Math.max(maxFiberDiscrepancy,Math.abs(signed));}
  for(let b=0;b<Q/2;b++)for(let t=0;t<N;t++){
   const a=c[(2*b)*N+t],z=c[(2*b+1)*N+t];
   if(t<8||t>N-8){unpaired+=a+z;continue}
   eligible++;
   if(a===z){mismatch++;if(a)bp++;else wp++;}
  }
  if(bp+wp!==mismatch)throw Error('count');
  result.push({N,pairs:eligible,unequal_interior:mismatch,two_black:bp,two_white:wp,
   signed_eligible_discrepancy:2*(bp-wp),uncounted_black:unpaired,fiberEnergy,maxFiberDiscrepancy});
 }
 return {length:L,black:c.reduce((a,b)=>a+b,0),results:result};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]||18)),null,2));
