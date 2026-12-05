'use strict';
const {mul,power,c2,c3,layers}=require('./verify-extremal-first-spheres.cjs');
function oneLong(){
 const D=10n**9n,al=1348092734n,au=al+1n,low=[0n],high=[0n];
 for(let k=1;k<=5;k++){let l=D,h=8n*D;while(h-l>1n){const m=(h+l)/2n;if(m*m-BigInt(k)*D*m-D*D<=0n)l=m;else h=m;}low[k]=l;high[k]=h;}
 const x=low[3],y=high[3],num=4n*x*x+2n*x*D,div=y*y+D*D;
 if(num<=4n*div||10000n*num*D**5n<=9475n*div*au**5n||9475n*(152n**2n-2n)<=9472n*152n**2n||9472n**2n<=897n*100000n)throw Error('one-long drift');
 for(const list of [[1],[5],Array(8).fill(2),[4,4,4],[4,...Array(7).fill(2)]]){
  let m=1n,d=1n;for(const k of list){m*=high[k]*D**BigInt(k);d*=al**BigInt(k+1);}
  if(1000n*m>=897n*d)throw Error('defect '+list);
 }
 for(const k of [2n,3n,4n])for(const l of [2n,3n,4n]){
  const F=(k*l-1n)**2n+k*k+l*l+1n;if(1000n**2n*F*D**4n>=897n**2n*(low[Number(k)]*low[Number(l)])**2n)throw Error('sign compatibility');
 }
 const c4=[4n,1n,1n,0n],tr=a=>a[0]+a[3],id=[1n,0n,0n,1n];
 const base=(ks)=>ks.reduce((a,k)=>mul(a,k),id);
 for(let j=2;j<=16;j++){
  const m=2*j-2,n=tr(mul(c4,power(c3,m+1))),t=tr(mul(power(c2,3),power(c3,m)));
  if(t!==n)throw Error('trace twin');
  for(let u=0;u<=m;u++)for(let v=0;u+v<=m;v++){
   const w=m-u-v,H=base([c2,power(c3,u),c2,power(c3,v),c2,power(c3,w)]),t=tr(H);
   if(t>n||(t===n)!==([u,v,w].filter(g=>g===0).length===2))throw Error('cluster maximum');
  }
 }
 const physical=[];
 for(const j of [2,3]){
  const n=Number(tr(mul(c4,power(c3,2*j-1)))),L=8*j+1,entry={n,L};
  for(const signed of [false,true]){
   const inf=signed?[1,4,11,20,32]:[1,3,6,10,16];while(inf.length<=L)inf.push(inf.at(-1)+inf.at(-2));
   const finite=layers(n,L,signed);if(finite.some((v,k)=>v!==inf[k]-(k===L?L*(signed?4:2):0)))throw Error('physical spheres');
   entry[signed?'signed':'projective']=[inf[L],finite[L]];
  }
  physical.push(entry);
 }
 return physical;
}
console.log(JSON.stringify(oneLong()));
