'use strict';
const T=10080,p=new Uint8Array(T),mask=(1n<<45n)-1n;p[0]=1;let d=1n;
for(let k=1;k<=9;k++){d^=d<<BigInt(k);for(let n=k;n<T;n++)p[n]^=p[n-k];}
const recurrence=d>>1n;
function parity(t){t^=t>>32n;t^=t>>16n;t^=t>>8n;t^=t>>4n;return Number(0x6996n>>(t&15n)&1n);}
function independent(a){const map=new Map();for(let x of a)while(x){const p=x&-x,b=map.get(p);if(b===undefined){map.set(p,x);break;}x^=b;}return [...map.values()];}
function test(weights){
 let b=Array.from({length:45},(_,j)=>1n<<BigInt(j)),lost=0;const stages=[];
 for(let n=0;n<2*T;n++){
  const free=weights.some(k=>n%k===0);
  const u=b.map(v=>(v<<1n&mask)|BigInt(free?0:parity(v&recurrence)));
  if(free)u.push(1n);const domain=u.length;let constraint=0;
  if(!p[n%T]){const i=u.findIndex(x=>x&1n);if(i>=0){const v=u.splice(i,1)[0];for(let j=0;j<u.length;j++)if(u[j]&1n)u[j]^=v;constraint=1;}}
  b=independent(u);lost+=domain-constraint-b.length;
  if((n+1)%T===0)stages.push({dim:b.length,lost});
 }
 return {weights,stages,block_dimension:stages[1].lost-stages[0].lost};
}
module.exports={test};
if(require.main===module){const a=[];for(let m=1;m<256;m++){const w=Array.from({length:8},(_,j)=>j+2).filter(k=>m&1<<(k-2));a.push(test(w));}console.log(JSON.stringify(a));}
