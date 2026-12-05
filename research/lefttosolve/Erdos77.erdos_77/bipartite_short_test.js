function run(){
 const E=[0,1,2,3,6,7,8,10,12,13,16],U=[4,5,9,11,14,15],T=[0,1,3,7,10,6],W=[2,4,5,8,9,11,12,13,14,15,16],h=E.length,t=W.length,n=h+t,N=h*t;
 const sq=new Set([1,2,4,8,9,13,15,16]),red=(a,b)=>sq.has((a-b+17)%17),assert=(b,m)=>{if(!b)throw Error(m)};
 const all=x=>Array.from({length:x},(_,i)=>i),vars=all(N),endpointMask=v=>(1<<Math.floor(v/t))|(1<<(h+v%t));
 const pc=x=>{let c=0;while(x){x&=x-1;c++}return c};
 const clauses=[];
 function add(v,w,c){clauses.push({v,w,c:+c,mask:endpointMask(v)|endpointMask(w)})}
 for(let e=0;e<h;e++)for(let w=0;w<t;w++){
  const v=e*t+w;
  for(const c of [true,false]){
   const common=all(U.length).filter(i=>red(E[e],U[i])===c&&red(W[w],T[i])===c);
   if(common.some(i=>common.some(j=>j>i&&red(U[i],U[j])===c)))add(v,v,c)
  }
  for(let x=w+1;x<t;x++){let c=red(W[w],W[x]);if(U.some((u,i)=>red(E[e],u)===c&&red(W[w],T[i])===c&&red(W[x],T[i])===c))add(v,e*t+x,c)}
  for(let x=e+1;x<h;x++){let c=red(E[e],E[x]);if(U.some((u,i)=>red(W[w],T[i])===c&&red(E[e],u)===c&&red(E[x],u)===c))add(v,x*t+w,c)}
 }
 function core(z){
  const a=clauses.filter(x=>!(x.mask&z));let P=new Set(a.flatMap(x=>[x.v,x.w]));
  while(true){const live=a.filter(x=>P.has(x.v)&&P.has(x.w)),A=[new Set(),new Set()];for(const x of live){A[x.c].add(x.v);A[x.c].add(x.w)}const Q=new Set([...P].filter(v=>A[0].has(v)&&A[1].has(v)));if(Q.size===P.size)return {P:[...P],a:live};P=Q}
 }
 function sat(a,z){
  const adj=Array.from({length:2*N},()=>[]),rev=Array.from({length:2*N},()=>[]);
  for(const {v,w,c,mask} of a){if(mask&z)continue;let p=2*v+c,q=2*w+c;for(const [x,y] of [[p,q^1],[q,p^1]]){adj[x].push(y);rev[y].push(x)}}
  const seen=new Set(),order=[],cc=Array(2*N).fill(-1);
  function dfs(x){seen.add(x);for(const y of adj[x])if(!seen.has(y))dfs(y);order.push(x)}
  function rdfs(x,c){cc[x]=c;for(const y of rev[x])if(cc[y]<0)rdfs(y,c)}
  for(let i=0;i<cc.length;i++)if(!seen.has(i))dfs(i);for(const i of order.reverse())if(cc[i]<0)rdfs(i,i);
  return vars.every(v=>cc[2*v]!==cc[2*v+1]);
 }
 function phaseGate(P,a){
  const adj=Array.from({length:N},()=>[]),phase=Array(N).fill(-1),J=new Set();
  for(const {v,w} of a)if(v!==w){adj[v].push(w);adj[w].push(v)}
  for(const v of P)if(phase[v]<0){phase[v]=0;const q=[v];for(let i=0;i<q.length;i++)for(const w of adj[q[i]])if(phase[w]<0){phase[w]=phase[q[i]]^1;q.push(w)}}
  for(const {v,w} of a)if(v!==w&&phase[v]===phase[w]&&!J.has(v)&&!J.has(w))J.add(adj[v].length>=adj[w].length?v:w);
  const active=P.filter(v=>!J.has(v)),dir=Array.from({length:N},()=>[]),pos=new Set(),neg=new Set();
  for(const {v,w,c} of a)if(!J.has(v)&&!J.has(w)){
   if(v===w){(phase[v]===c?neg:pos).add(v);continue}
   assert(phase[v]!==phase[w],"bad residual phase");
   if(c===phase[v])dir[v].push(w);else dir[w].push(v)
  }
  function reachable(cut){
   const q=[...pos].filter(v=>!cut.has(v)),s=new Set(q);
   for(let i=0;i<q.length;i++)for(const w of dir[q[i]])if(!cut.has(w)&&!s.has(w)){s.add(w);q.push(w)}
   return ![...neg].some(v=>s.has(v))
  }
  const S=2*N,Tn=S+1,cap=Array.from({length:Tn+1},()=>new Map()),inf=N+1;
  function arc(u,v,c){cap[u].set(v,(cap[u].get(v)||0)+c);if(!cap[v].has(u))cap[v].set(u,0)}
  for(const v of active){arc(2*v,2*v+1,1);if(pos.has(v))arc(S,2*v,inf);if(neg.has(v))arc(2*v+1,Tn,inf);for(const w of dir[v])arc(2*v+1,2*w,inf)}
  let flow=0,reached;
  while(true){const prev=Array(Tn+1).fill(-1),q=[S];prev[S]=S;for(let i=0;i<q.length&&prev[Tn]<0;i++)for(const [v,c] of cap[q[i]])if(c>0&&prev[v]<0){prev[v]=q[i];q.push(v)}
   if(prev[Tn]<0){reached=new Set(q);break}
   let d=inf;for(let v=Tn;v!==S;v=prev[v])d=Math.min(d,cap[prev[v]].get(v));
   for(let v=Tn;v!==S;v=prev[v]){let u=prev[v];cap[u].set(v,cap[u].get(v)-d);cap[v].set(u,cap[v].get(u)+d)}flow+=d
  }
  const C=active.filter(v=>reached.has(2*v)&&!reached.has(2*v+1));assert(C.length===flow&&reachable(new Set(C)),"mincut not separator");
  assert((flow===0)===reachable(new Set()),"zero flow mismatch");
  const coverPairs=[...J,...C];
  let mask=0;for(const v of coverPairs)mask|=endpointMask(v);
  const es=all(n).filter(i=>mask&(1<<i));let best=Infinity,chosen=0;
  for(let z=0;z<(1<<es.length);z++){let d=pc(z);if(d>=best)continue;let y=0;for(let i=0;i<es.length;i++)if(z&(1<<i))y|=1<<es[i];if(coverPairs.every(v=>endpointMask(v)&y)){best=d;chosen=y}}
  assert(sat(a,chosen),"separator endpoint cover failed");
  if(!J.size)assert((flow===0)===sat(a,0),"bipartite iff mismatch");
  return {j:J.size,flow,charge:best,chosen}
 }
 function exact(P,a){let mask=0;for(const v of P)mask|=endpointMask(v);const es=all(n).filter(i=>mask&(1<<i));for(let d=0;d<=es.length;d++)for(let z=0;z<(1<<es.length);z++)if(pc(z)===d){let y=0;for(let i=0;i<es.length;i++)if(z&(1<<i))y|=1<<es[i];if(sat(a,y))return d}throw Error("no cover")}
 function cyclic(P){const par=all(n);function root(x){while(par[x]!==x)x=par[x];return x}for(const v of P){let a=root(Math.floor(v/t)),b=root(h+v%t);if(a===b)return true;par[a]=b}return false}
 let rng=819;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}
 function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
 const full=(1<<n)-1,counts={empty:0,bipartite:0,nonbipartite:0,bipartite_cyclic_endpoint:0,bipartite_sat:0,exact_gate:0,strict_matching_discount:0,nonbipartite_exact_gate:0},examples=[];
 for(let i=0;i<1500;i++){
  const es=sample(h,1+rand(5)),ws=sample(t,1+rand(5)),z=full^([...es,...ws.map(w=>h+w)].reduce((m,v)=>m|(1<<v),0)),{P,a}=core(z);
  if(!P.length){counts.empty++;assert(sat(clauses,z),"empty core");continue}
  const d=phaseGate(P,a),opt=exact(P,a);
  assert(opt<=d.charge,"upper bound below optimum");assert(sat(clauses,z|d.chosen),"unpeeled short failed after endpoint cover");
  if(!d.j){counts.bipartite++;if(cyclic(P))counts.bipartite_cyclic_endpoint++;if(!d.flow)counts.bipartite_sat++;if(d.charge===opt)counts.exact_gate++;if(d.charge<d.flow){counts.strict_matching_discount++;if(examples.length<5)examples.push({old:es.map(e=>E[e]),new:ws.map(w=>W[w]),flow:d.flow,charge:d.charge,opt})}}
  else {counts.nonbipartite++;if(d.charge===opt)counts.nonbipartite_exact_gate++}
 }
 return {cases:1500,counts,examples}
}
console.log(JSON.stringify(run(), null, 2));
