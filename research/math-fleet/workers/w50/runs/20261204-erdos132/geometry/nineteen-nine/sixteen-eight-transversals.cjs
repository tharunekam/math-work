'use strict';
/* All 32 transversals of the pure five-edge diameter matching, in polygon order. */
const pop=x=>{let n=0;while(x){n++;x&=x-1;}return n;};
const signed=Array.from({length:32},(_,x)=>x|((31^x)<<5));
const adjacent=Array.from({length:10},(_,i)=>(1<<i)|(1<<((i+1)%10)));
const kinds=[0,...Array.from({length:10},(_,i)=>1<<i),...adjacent];
const eqEdges=Array.from({length:10},(_,i)=>(1<<i)|(1<<((i+4)%10)));
function rotate(mask,shift,reflect){let out=0;for(let i=0;i<10;i++)if(mask>>i&1)out|=1<<((shift+(reflect?-i:i)+10)%10);return out;}
function orbitH(H){const all=[];for(const refl of [false,true])for(let s=0;s<10;s++){
 let q=0;eqEdges.forEach((e,j)=>{if(H>>j&1)q|=1<<eqEdges.indexOf(rotate(e,s,refl));});all.push(q);
 }return [...new Set(all)].sort((a,b)=>a-b);}
function build(){
 const dict=new Map(),q=new Uint8Array(32),members=kinds.map(k=>signed.map((v,j)=>!(v&k)?j:-1).filter(j=>j>=0));
 // The multiset lists outsiders without a penultimate-length neighbor among the outsiders.
 function enumerate(lo,s,union){
  const t=6-s.length;if(t!==1&&t!==6){const tag=String.fromCharCode(...q);let list=dict.get(tag);if(!list){list=[];dict.set(tag,list);}list.push({t,union,k:s.slice()});}
  if(s.length===6)return;
  for(let k=lo;k<kinds.length;k++){const J=members[k];if(J.some(j=>q[j]>=3))continue;
   for(const j of J)q[j]++;s.push(k);enumerate(k,s,union|kinds[k]);s.pop();for(const j of J)q[j]--;}
 }
 enumerate(0,[],0);return dict;
}
function run(){
 const dict=build(),need=new Uint8Array(1024);for(let x=1;x<1024;x++){const b=x&-x;
  need[x]=1+Math.min(need[x^b],...adjacent.filter(a=>(a&b)&&(a&x)===a).map(a=>need[x^a]));}
 const rows=[];
 for(let H=0;H<1024;H++){const orbit=orbitH(H);if(orbit[0]!==H)continue;
  const baseline=signed.map(s=>eqEdges.reduce((a,e,k)=>(H>>k&1)&&(s&e)===e?a|e:a,0));let solutions=[];
  for(let M=0;M<1024;M++){if(need[M]>6)continue;
   const target=signed.map((s,j)=>pop((s&M)|baseline[j])-2);if(target.some(x=>x<0||x>3))continue;
   const found=dict.get(String.fromCharCode(...target));if(!found)continue;
   const ok=found.filter(c=>(c.union&~M)===0&&need[M&~c.union]<=c.t);
   if(ok.length)solutions.push({M,extensions:ok.length,outsiderEdgeEndpoints:[...new Set(ok.map(v=>v.t))].sort()});
  }rows.push({H,orbitSize:orbit.length,edgeCount:pop(H),solutions});
 }return {test:'16/8 pure matching, 32 eleven-site transversals',rows};
}
module.exports={run,build,kinds,signed,eqEdges,adjacent,orbitH,pop};
if(require.main===module)console.log(JSON.stringify(run()));
