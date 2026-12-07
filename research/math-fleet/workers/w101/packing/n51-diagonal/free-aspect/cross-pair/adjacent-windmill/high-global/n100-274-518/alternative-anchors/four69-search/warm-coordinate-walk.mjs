export function improveCoupled(side,source,opt,axisCut,locate) {
 let rng=opt.seed??1,rand=()=>((rng=(Math.imul(rng,1664525)+1013904223)>>>0)/4294967296);
 let p=source.map(t=>t.slice()),n=p.length;
 const weights=opt.weights?opt.weights.map(t=>Int16Array.from(t)):Array.from({length:n},()=>new Int16Array(n).fill(1));
 function area(a,b){return Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));}
 function score(){let cost=0,weighted=0;const hits=[],energy=Array(n).fill(0);for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=area(p[i],p[j]);if(a){hits.push([i,j,a]);cost+=a;weighted+=weights[i][j]*a;energy[i]+=weights[i][j]*a;energy[j]+=weights[i][j]*a;}}return{cost,weighted,hits,energy};}
 const start=Date.now(),initial=score().cost,marks=[];let best=initial,bestTiles=p.map(t=>t.slice()),cutCalls=0,relocations=0,penalties=0,iterations=0;
 function record(r){if(r.cost<best){best=r.cost;bestTiles=p.map(t=>t.slice());marks.push([iterations,best,r.hits.length]);}}
 while(Date.now()-start<(opt.ms??10000)&&iterations<(opt.iters??2000)&&best){
  const before=score();record(before);
  let improved=false;
  const radius=iterations%11===0?32:iterations%5===0?16:6,first=rand()<.5?1:0;
  for(const d of [first,1-first]){
   const r=axisCut(side,p,d,{weights,radius});cutCalls++;p=r.tiles;record(score());
   if(r.actual<r.actualStart)improved=true;
  }
  if(improved&&iterations%5!==4){iterations++;continue;}
  const c=score(),active=[...new Set(c.hits.flatMap(([i,j])=>[i,j]))].sort((a,b)=>c.energy[b]-c.energy[a]);
  if(!active.length)break;
  const i=active[iterations%3?Math.floor(rand()*Math.min(8,active.length)):0],map=Object.fromEntries(p.map(([k],j)=>[k,weights[i][j]]));
  const sol=locate(side,p.filter((_,j)=>j!==i),p[i][0],map,rand);
  if(sol.weighted<=c.energy[i]&&sol.pose.some((v,h)=>p[i][h]!==v)){p[i]=sol.pose;relocations++;if(sol.weighted<c.energy[i])improved=true;record(score());}
  if(!improved){
   const s=score(),max=Math.max(...s.hits.map(([a,b,w])=>w/weights[a][b]));
   for(const [a,b,w]of s.hits)if(w/weights[a][b]>=max*(.82+rand()*.15)){weights[a][b]++;weights[b][a]++;penalties++;}
   if(iterations%9===8&&rand()<.6){
    const j=active[Math.floor(rand()*active.length)],q=p[j],x=Math.min(q[1],side-q[4]),y=Math.min(q[2],side-q[3]);p[j]=[q[0],x,y,q[4],q[3]];
   }
  }
  iterations++;
 }
 record(score());return{initial,best,bestTiles,marks,iterations,cutCalls,relocations,penalties,lastTiles:p,lastWeights:weights.map(t=>Array.from(t)),elapsedMs:Date.now()-start};
}