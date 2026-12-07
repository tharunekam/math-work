'use strict';
function independent(out,n,expected,goal){
const N=BigInt(goal),mult=1000000n;
if(out.orders[0]!==n||out.shelves.length!==expected.length-1)throw Error('outer domain');
let count=0,low;
for(let t=0;t<out.shelves.length;t++){const s=out.shelves[t],cuts=new Set([s.energy[0],s.energy[1]]);if(s.energy[0]!==expected[t]||s.energy[1]!==expected[t+1])throw Error('shelf gap');const b=s.prices[0].breaks;
for(const a of s.rectangles){count++;const [l,r]=a.energy,[y,z]=a.varianceHundredths,i=b.indexOf(y),j=b.indexOf(z);if(l<expected[t]||r>expected[t+1]||l>=r||i<0||i>=j)throw Error('row domain');if(a.rawGainMillionths!==Math.min(...s.prices.flatMap(v=>v.raw.slice(i+1,j+1))))throw Error('bin cost');
const [p,q]=a.lower.map(BigInt);if(p*mult<N*q)throw Error('failed lower');if(!low||p*low[1]<low[0]*q)low=[p,q];cuts.add(l);cuts.add(r);}
const q=[...cuts].sort((a,b)=>a-b),tops=Math.max(...s.prices.map(v=>v.maxVariance));
for(const tick of [...q.map(x=>2*x),...q.slice(1).map((x,i)=>x+q[i])]){const intervals=s.rectangles.filter(a=>2*a.energy[0]<=tick&&tick<=2*a.energy[1]).map(a=>a.varianceHundredths).sort((a,b)=>a[0]-b[0]);let v=0;for(const p of intervals){if(v<p[0])throw Error('uncovered variance');v=Math.max(v,p[1]);}if(10000*v<tops)throw Error('incomplete last variance');}}
if(!out.leastAdjustedLower.every((v,i)=>BigInt(v)===low[i]))throw Error('global reported minimum');
return {orders:out.orders,shelves:out.shelves.map(v=>v.energy),rectangles:count,min:low.map(String),millionthGoal:goal,endpointAndMidpointCheck:true};}
const fs=require('fs');const r=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));const n=r.orders[0];
const worlds={61:[[2200,2600,3200,4000,4800,5400],1192850],64:[[2246,2600,3200,4000,4500,4786],1192755],65:[[2300,2600,3200,4000,4800,5400],1192728],67:[[2049,2600,3200,4000,4800,5400],1192675]};
const [cuts,goal]=worlds[n];const v=independent(r,n,cuts,goal);console.log(JSON.stringify(v));
