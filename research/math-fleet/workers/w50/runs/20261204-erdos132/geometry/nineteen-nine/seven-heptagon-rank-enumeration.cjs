'use strict';
const {rangeProp}=require('./branch-endpoints.cjs');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
const geo=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const alg=require('./seven-endpoint-distance-algebra.cjs');
function allHeptagonalRanks(Q,lo=0,hi=Infinity,each=()=>{}){
 const n=7,K=Q-2,statistics={necklaces:0,admissibleTurns:0,complete:0},edges=[],id=Array.from({length:7},()=>[]);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){id[a][b]=id[b][a]=edges.length;edges.push([a,b]);}
 const V=i=>(i%7+7)%7*3%7,E=(a,h)=>id[V(a)][V(a+h)];
 const diameters=Array.from({length:7},(_,i)=>edges[E(i,1)]),turn=Array(7).fill(0),R=Array(21).fill(Q);
 const THREE=Array.from({length:7},(_,i)=>E(i,3));
 function visitWord(){
  let word=turn.join('');
  for(let shift=0;shift<n;shift++)for(let dir of [1,-1])if(turn.map((_,i)=>turn[(shift+dir*i+14)%7]).join('')<word)return;
  const h=statistics.necklaces++;if(h<lo||h>=hi)return;
  const pairs=[],keys=new Map(),instances=[];
  for(let i=0;i<n;i++){R[E(i-1,2)]=turn[i];const t=[turn[(i+1)%7],turn[(i+2)%7]].sort((a,b)=>a-b),u=t.join(',');if(!keys.has(u)){keys.set(u,pairs.length);pairs.push(t);}instances.push(keys.get(u));}
  const m=pairs.length,min=Array(m).fill(2),max=Array(m).fill(Q-1),pred=Array.from({length:m},()=>[]),succ=Array.from({length:m},()=>[]);
  for(let a=0;a<m;a++)for(let b=0;b<m;b++)if(a!==b&&pairs[a][0]>=pairs[b][0]&&pairs[a][1]>=pairs[b][1]){pred[b].push(a);succ[a].push(b);}
  for(let i=0;i<7;i++){const a=V(i),b=(a+1)%7,c=(a+2)%7,g=instances[i];min[g]=Math.max(min[g],1+R[id[a][b]],1+R[id[b][c]]);}
  for(let k=0;k<m;k++)for(let j=0;j<m;j++)for(const i of pred[j]){min[j]=Math.max(min[j],min[i]+1);max[i]=Math.min(max[i],max[j]-1);}
  if(min.some((v,i)=>v>max[i]))return;statistics.admissibleTurns++;
  const seq=Array.from({length:m},(_,j)=>j).sort((a,b)=>(max[a]-min[a])-(max[b]-min[b])||a-b),assigned=Array(m).fill(0);
  function extend(hop){if(hop===m){
    for(let i=0;i<7;i++)R[THREE[i]]=assigned[instances[i]];
    if(new Set(R).size!==Q)return;statistics.complete++;each(h,word,R,diameters);return;
   }
   const j=seq[hop];let L=min[j],H=max[j];for(const u of pred[j])if(assigned[u])L=Math.max(L,assigned[u]+1);for(const u of succ[j])if(assigned[u])H=Math.min(H,assigned[u]-1);
   for(let a=L;a<=H;a++){assigned[j]=a;extend(hop+1);}assigned[j]=0;
  }extend(0);
 }
 function enumerate(i){if(i===7){visitWord();return;}for(let v=1;v<=K;v++){turn[i]=v;enumerate(i+1);}}enumerate(0);return statistics;
}
function project(Q,lo,hi){
 const angle=angleTest(7,7,true),test=geo.testPrincipal(()=>false),cache=new Map(),order=Array.from({length:Q},(_,j)=>j+1),good=[],status={};
 const record=k=>{status[k]=(status[k]||0)+1;};
 const stat=allHeptagonalRanks(Q,lo,hi,(index,word,R,D)=>{
  const seed=R.map(r=>1<<(r-1)),g=rangeProp({m:7,w:D,seed},7,Q);if(!g.ok){record(g.rule);return;}
  const rule=angle(seed,g.circles)||test(7,seed,cache,geo.gram);if(rule){record(rule);return;}
  const cone=alg.rowCone(alg.fullGramRows(R,order).rows,Q<=6?30000:180);
  if(!cone.ok){record(cone.rule);return;}record('open');good.push({index,word,R:R.slice(),free:cone.free});
 });return {stat,status,good};
}
module.exports={allHeptagonalRanks,project};
if(require.main===module){const [q,a,b]=process.argv.slice(2).map(Number);console.log(JSON.stringify(project(q,a,b)));}
