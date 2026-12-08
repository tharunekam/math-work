// Run with the t=37 stdout of outside-pin-bank-caps.mjs. Grade heavy roots at supports 9 and larger.
import {readFileSync} from "node:fs";
import {coarseShellSupport} from "./heavy-root-two-pin-shell-caps.mjs";
const norm=(x,y)=>(x*x+2*y*y)%5;
const h=(u,v)=>norm(u%5-v%5,(u/5|0)-(v/5|0));
function weightedShell(w,s,t){
 const m=w.at(-1),n=s+t,L=n+1,weights=[...Array(s-w.length).fill(1),...w.slice(0,-1)];
 const C=Math.floor((n*(n-1)/2-w.reduce((a,v)=>a+v*(v-1)/2,0))/L);
 let placements=0,survivors=0;
 for(let total=4;total<=C;total++)for(const {P,caps,Q} of coarseShellSupport(m,total,s).out){
  const order=Array.from({length:s-1},(_,i)=>i).sort((i,j)=>caps[i]-caps[j]);
  if(order.some((i,j)=>weights[j]>caps[i]))continue;
  const M=Array(s-1),tally=new Int32Array(5);
  function place(k,available){
   if(k===s-1){placements++;if([1,2,3,4].every(a=>tally[a]>=Q[a]*L))survivors++;return;}
   const i=order[k];let previous=0;
   for(let j=0;j<weights.length;j++){
    const bit=1<<j,wj=weights[j];if(!(available&bit)||wj>caps[i]||wj===previous)continue;
    previous=wj;M[i]=wj;tally[h(P[i],0)]+=m*wj;
    for(let z=0;z<k;z++){const a=order[z];tally[h(P[i],P[a])]+=wj*M[a];}
    place(k+1,available^bit);
    for(let z=0;z<k;z++){const a=order[z];tally[h(P[i],P[a])]-=wj*M[a];}
    tally[h(P[i],0)]-=m*wj;
   }
  }
  place(0,(1<<(s-1))-1);
 }
 return {s,w,C,placements,survivors};
}
const target=Number(process.argv[3]||37);
if(target!==37&&target!==38)throw Error("unsupported extras");
const coarse={},cache=new Map(),weighted=[];
for(const line of readFileSync(process.argv[2],"utf8").trim().split(/\r?\n/)){
 const [label,tt,ss,raw]=line.split(" ");if(label!=="profile")continue;
 const t=+tt,s=+ss,w=raw.split(",").map(Number),m=w.at(-1);if(t!==target||s<9||m<20)continue;
 const n=s+t,C=Math.floor((n*(n-1)/2-w.reduce((a,v)=>a+v*(v-1)/2,0))/(n+1));
 const key=[s,m,C].join(",");if(!cache.has(key))cache.set(key,coarseShellSupport(m,C,s));
 const r=cache.get(key),weights=[...Array(s-w.length).fill(1),...w.slice(0,-1)];
 coarse[key]??={profiles:0,shells:r.out.length};coarse[key].profiles++;
 if(!r.out.some(z=>z.caps.slice().sort((a,b)=>a-b).every((c,i)=>weights[i]<=c)))continue;
 const result=weightedShell(w,s,t);if(result.survivors)throw Error("unexcluded "+line);weighted.push(result);
}
console.log(JSON.stringify({coarse,weighted},null,2));
