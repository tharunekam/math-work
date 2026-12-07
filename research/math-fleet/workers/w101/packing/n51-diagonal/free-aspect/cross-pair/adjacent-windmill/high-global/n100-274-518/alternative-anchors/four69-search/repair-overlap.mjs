export function optimizeOverlap(side,raw,locate,options={}){
 const p=raw.map(t=>t.slice()),n=p.length;
 const weights=Array.from({length:n},()=>new Int16Array(n).fill(1));
 const weightFor=(i)=>Object.fromEntries(p.map(([k],j)=>[k,weights[i][j]]));
 function area(a,b){return Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));}
 function conflicts(){const list=[],energy=Array(n).fill(0);let sum=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=area(p[i],p[j]);if(a){list.push({i,j,a,utility:a/weights[i][j]});energy[i]+=a*weights[i][j];energy[j]+=a*weights[i][j];sum+=a;}}
 return{list,energy,sum};}
 let rng=options.seed??1;const random=()=>((rng=(Math.imul(rng,1664525)+1013904223)>>>0)/4294967296);
 let initial=conflicts(),best=initial.sum,bestTiles=p.map(t=>t.slice()),bestMarks=[],moves=0,penalties=0,solves=0;
 const started=Date.now();
 for(let it=0;it<(options.iterations??1500)&&Date.now()-started<(options.milliseconds??20000)&&best;it++){
  const c=conflicts();if(c.sum<best){best=c.sum;bestTiles=p.map(t=>t.slice());bestMarks.push([it,best,c.list.length]);if(!best)break;}
  const active=[...new Set(c.list.flatMap(t=>[t.i,t.j]))].sort((a,b)=>c.energy[b]-c.energy[a]);
  if(!active.length)break;
  if(it%5===4)active.reverse();else if(it%3===1){const start=Math.floor(random()*active.length);active.push(...active.splice(0,start));}
  let moved=false,flat=null;
  for(const i of active){
    const sol=locate(side,p.filter((_,j)=>j!==i),p[i][0],weightFor(i),random);solves++;
    if(sol.weighted<c.energy[i]){p[i]=sol.pose;moved=true;moves++;break;}
    if(sol.weighted===c.energy[i]&&sol.pose.slice(1).some((v,j)=>v!==p[i][j+1])&&(!flat||random()<.4))flat={i,pose:sol.pose};
  }
  if(moved)continue;
  const utility=Math.max(...c.list.map(t=>t.utility));for(const t of c.list)if(t.utility>=utility*.91){weights[t.i][t.j]++;weights[t.j][t.i]++;penalties++;}
  if(flat&&random()<.6){p[flat.i]=flat.pose;moves++;}
  if(it%3===0||(!flat&&it%2)){
   const contacts=new Set(active);const near=[];
   for(const i of active)for(let j=0;j<n;j++)if(!contacts.has(j)){
    const a=p[i],b=p[j],gap=Math.max(0,a[1]-b[1]-b[3],b[1]-a[1]-a[3])+Math.max(0,a[2]-b[2]-b[4],b[2]-a[2]-a[4]);
    if(gap<15)near.push(j);
   }
   if(near.length){const i=near[Math.floor(random()*near.length)],sol=locate(side,p.filter((_,j)=>j!==i),p[i][0],weightFor(i),random);solves++;if(sol.weighted<=c.energy[i]){p[i]=sol.pose;moves++;}}
  }
 }
 const final=conflicts();if(final.sum<best){best=final.sum;bestTiles=p.map(t=>t.slice());}
 return{initial:initial.sum,best,bestTiles,bestMarks,moves,penalties,solves,elapsedMs:Date.now()-started,last:final.sum};
}