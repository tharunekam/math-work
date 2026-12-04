function run(){
 const sq=new Set([1,2,4,8,9,13,15,16]),red=(a,b)=>sq.has((a-b+17)%17),assert=(b,m)=>{if(!b)throw Error(m)};
 const pc=x=>{let c=0;while(x){x&=x-1;c++}return c};
 function* comb(n,k,i=0,a=[]){if(k===0){yield a;return}for(let j=i;j<=n-k;j++)yield* comb(n,k-1,j+1,[...a,j])}
 const clique=(s,c,V)=>[...comb(s.length,2)].every(([i,j])=>red(V[s[i]],V[s[j]])===c);
 assert([...comb(17,4)].every(s=>[true,false].every(c=>!clique(s,c,Array.from({length:17},(_,i)=>i)))),"Paley17 avoidance");
 function evaluate(E,U,T,W){
  const h=E.length,t=W.length,n=h+t,u=U.length;
  assert([...comb(u,2)].every(([i,j])=>red(U[i],U[j])===red(T[i],T[j])),"retained embedding");
  const cores=c=>[1,2].flatMap(k=>[...comb(u,k)].filter(s=>clique(s,c,U)));
  let raw=0;const groupMap=new Map();
  for(const s of cores(true))for(const v of cores(false)){
   if(s.some(i=>v.includes(i)))continue;
   const a=4-s.length,b=4-v.length,cap=a===3&&b===3?5:Math.max(a,b)-1;
   const member=(x,V)=>s.every(i=>red(x,V[i]))&&v.every(i=>!red(x,V[i]));
   let em=0,wm=0;E.forEach((x,i)=>{if(member(x,U))em|=1<<i});W.forEach((x,i)=>{if(member(x,T))wm|=1<<(h+i)});
   assert(pc(em)<=cap&&pc(wm)<=cap,"side capacity");
   const m=em|wm;if(pc(m)>cap){raw++;groupMap.set(m+":"+cap,[m,cap])}
  }
  const groups=[...groupMap.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]),byCap={};
  groups.forEach(([m,c])=>byCap[c]=(byCap[c]||0)+1);
  let costs=[],best=[],cost=0;
  for(cost=0;cost<=Math.min(h,t);cost++){
   let count=0;best=[];
   for(const z of comb(n,cost)){count++;const mask=z.reduce((m,i)=>m|(1<<i),0);if(groups.every(([m,c])=>pc(m&~mask)<=c))best.push(mask)}
   costs.push({size:cost,tested:count,feasible:best.length});if(best.length)break;
  }
  const clauses=[];
  for(const c of [true,false])for(const [a,b] of [[1,1],[1,2],[2,1]])for(const es of comb(h,a))for(const ws of comb(t,b)){
   if(!clique(es,c,E)||!clique(ws,c,W))continue;
   const common=Array.from({length:u},(_,i)=>i).filter(i=>es.every(e=>red(E[e],U[i])===c)&&ws.every(w=>red(W[w],T[i])===c));
   if(![...comb(common.length,4-a-b)].some(s=>clique(s.map(i=>common[i]),c,U)))continue;
   clauses.push({mask:es.reduce((m,i)=>m|(1<<i),0)|ws.reduce((m,i)=>m|(1<<(h+i)),0),c:+c,v:es.flatMap(e=>ws.map(w=>e*t+w))});
  }
  function check(z){
   const size=2*h*t,adj=Array.from({length:size},()=>[]),rev=Array.from({length:size},()=>[]),binary=Array.from({length:size},()=>[]),seeds=[];
   for(const {mask,c,v} of clauses){if(mask&z)continue;const p=2*v[0]+c,q=2*v[v.length-1]+c;for(const [x,y] of [[p,q^1],[q,p^1]]){adj[x].push(y);rev[y].push(x);if(v.length===2)binary[x].push([y,mask])}if(v.length===1)seeds.push([p^1,mask]);}
   const seen=new Set(),order=[],comp=Array(size).fill(-1);
   function dfs(x){seen.add(x);for(const y of adj[x])if(!seen.has(y))dfs(y);order.push(x)}
   function dfs2(x,i){comp[x]=i;for(const y of rev[x])if(comp[y]<0)dfs2(y,i)}
   for(let i=0;i<size;i++)if(!seen.has(i))dfs(i);
   order.reverse().forEach(x=>{if(comp[x]<0)dfs2(x,x)});
   let sat=true;for(let x=0;x<size;x+=2)if(comp[x]===comp[x+1])sat=false;
   const dist=Array(size).fill(-1),support=Array(size).fill(0),queue=[];
   for(const [p,m] of seeds)if(dist[p]<0){dist[p]=0;support[p]=m;queue.push(p)}
   for(let i=0;i<queue.length;i++){let x=queue[i];for(const [y,m] of binary[x])if(dist[y]<0){dist[y]=dist[x]+1;support[y]=support[x]|m;queue.push(y)}}
   let steps=null,endpointCount=null;
   for(let x=0;x<size;x+=2){if(dist[x]<0||dist[x+1]<0)continue;let d=dist[x]+dist[x+1],n=pc(support[x]|support[x+1]);if(steps===null||d<steps||(d===steps&&n<endpointCount)){steps=d;endpointCount=n}}
   assert(steps===null||!sat,"unit propagation soundness");
   return {sat,unit_path_total_binary_steps:steps,unit_support_endpoints:endpointCount};
  }
  const bestChecks=best.map(mask=>({mask,...check(mask)})),stepCounts={};
  bestChecks.forEach(x=>{const k=x.unit_path_total_binary_steps===null?"none":x.unit_path_total_binary_steps;stepCounts[k]=(stepCounts[k]||0)+1});
  const result={h,t,raw_overload_groups:raw,distinct_overload_groups:groups.length,distinct_by_capacity:byCap,minimum_capacity_cover:cost,cover_counts:costs,minimum_cover_checks:bestChecks,short_candidate_clauses:clauses.length,unit_propagation_step_counts:stepCounts};
  if(h===11){const mask=((1<<h)-1)^(1<<E.indexOf(13));result.cost_ten_cover={mask,...check(mask)};assert(cost===9&&bestChecks.length===32&&bestChecks.every(x=>!x.sat)&&result.cost_ten_cover.sat,"strict local-to-short gap");}
  else assert(cost===9&&bestChecks.length===2&&bestChecks.every(x=>x.sat),"exact binary certificate");
  return result;
 }
 return {short_full_gap:evaluate([0,1,2,3,6,7,8,10,12,13,16],[4,5,9,11,14,15],[0,1,3,7,10,6],[2,4,5,8,9,11,12,13,14,15,16]),singleton_binary_gap:evaluate([0,4,6,7,8,9,11,13,14],[1,2,3,5,10,12,15,16],[0,1,9,8,2,11,14,13],[3,4,5,6,7,10,12,15,16])};
}
console.log(JSON.stringify(run(), null, 2));
