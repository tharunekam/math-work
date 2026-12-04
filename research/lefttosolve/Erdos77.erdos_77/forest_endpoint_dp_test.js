function run(){
 const E=[0,1,2,3,6,7,8,10,12,13,16],U=[4,5,9,11,14,15],T=[0,1,3,7,10,6],W=[2,4,5,8,9,11,12,13,14,15,16],h=E.length,t=W.length,n=h+t;
 const sq=new Set([1,2,4,8,9,13,15,16]),red=(a,b)=>sq.has((a-b+17)%17),assert=(b,m)=>{if(!b)throw Error(m)};
 const all=x=>Array.from({length:x},(_,i)=>i),vars=all(h*t),endpointMask=v=>(1<<Math.floor(v/t))|(1<<(h+v%t));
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
  const adj=Array.from({length:2*h*t},()=>[]),rev=Array.from({length:2*h*t},()=>[]);
  for(const {v,w,c,mask} of a){if(mask&z)continue;let p=2*v+c,q=2*w+c;for(const [x,y] of [[p,q^1],[q,p^1]]){adj[x].push(y);rev[y].push(x)}}
  const seen=new Set(),order=[],cc=Array(2*h*t).fill(-1);
  function dfs(x){seen.add(x);for(const y of adj[x])if(!seen.has(y))dfs(y);order.push(x)}
  function rdfs(x,c){cc[x]=c;for(const y of rev[x])if(cc[y]<0)rdfs(y,c)}
  for(let i=0;i<cc.length;i++)if(!seen.has(i))dfs(i);for(const i of order.reverse())if(cc[i]<0)rdfs(i,i);
  return vars.every(v=>cc[2*v]!==cc[2*v+1]);
 }
 const INF=1000000;
 function forestDP(P,a){
  const adj=Array.from({length:n},()=>[]),par=all(n),stars=Array.from({length:n},()=>[]);
  function root(x){while(par[x]!==x)x=par[x];return x}
  for(const v of P){let e=Math.floor(v/t),w=h+v%t,x=root(e),y=root(w);if(x===y)return null;par[x]=y;adj[e].push([w,v]);adj[w].push([e,v])}
  for(const c of a){const x=Math.floor(c.v/t)===Math.floor(c.w/t)?Math.floor(c.v/t):h+c.v%t;stars[x].push(c)}
  const seen=new Set(),bad=[];
  for(let x=0;x<n;x++){
   const es=adj[x].map(y=>y[1]),colors=new Map(es.map(v=>[v,0])),seenColor=new Map(es.map(v=>[v,new Set()]));let satLocal=false;
   for(let mask=0;mask<(1<<es.length);mask++){es.forEach((v,i)=>colors.set(v,(mask>>i)&1));if(stars[x].some(({v,w,c})=>colors.get(v)===c&&colors.get(w)===c))continue;satLocal=true;es.forEach(v=>seenColor.get(v).add(colors.get(v)))}
   if(!satLocal||es.some(v=>seenColor.get(v).size!==2))bad.push(x);
  }
  function msg(x,parent,pe){
   seen.add(x);const kids=adj[x].filter(([y])=>y!==parent).map(([y,v])=>({v,child:msg(y,x,v)}));
   const D=1+kids.reduce((s,{child})=>s+Math.min(child.D,child.K[0]),0),K=[];
   for(const ps of [-1,0,1]){
    if(pe===null&&ps!==-1){K.push(INF);continue}
    let best=INF;const colors=new Map();if(pe!==null)colors.set(pe,ps);
    function rec(i,cost){if(cost>=best)return;if(i===kids.length){if(stars[x].some(({v,w,c})=>colors.get(v)===c&&colors.get(w)===c))return;best=cost;return}
     const {v,child}=kids[i];for(const z of [-1,0,1]){colors.set(v,z);rec(i+1,cost+(z===-1?child.D:child.K[z+1]))}}
    rec(0,0);K.push(best);
   }
   return {D,K};
  }
  let cost=0;for(let x=0;x<n;x++)if(!seen.has(x)&&adj[x].length){const m=msg(x,-1,null);cost+=Math.min(m.D,m.K[0])}
  return {cost,bad:bad.length};
 }
 function brute(P,a){let mask=0;for(const v of P)mask|=endpointMask(v);const vs=all(n).filter(i=>mask&(1<<i));for(let d=0;d<=vs.length;d++)for(let z=0;z<(1<<vs.length);z++)if(pc(z)===d){let cover=0;for(let j=0;j<vs.length;j++)if(z&(1<<j))cover|=1<<vs[j];if(sat(a,cover))return d}throw Error("no cover")}
 let rng=819;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}
 function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
 const full=(1<<n)-1,counts={empty:0,cyclic:0,forest:0,sat_forest:0,unsat_forest:0,flexible_forest:0,strict_below_bad_star_cost:0},hist={},examples=[];
 for(let i=0;i<5000;i++){
  const es=sample(h,1+rand(5)),ws=sample(t,1+rand(5)),z=full^([...es,...ws.map(w=>h+w)].reduce((m,v)=>m|(1<<v),0)),{P,a}=core(z);
  if(!P.length){counts.empty++;assert(sat(clauses,z),"empty core");continue}
  const d=forestDP(P,a);if(!d){counts.cyclic++;continue}counts.forest++;
  assert(d.cost===brute(P,a),"DP/brute exact cost mismatch");
  assert((d.cost===0)===sat(clauses,z),"DP/full short SAT mismatch");
  if(d.cost===0)counts.sat_forest++;else counts.unsat_forest++;if(d.bad===0)counts.flexible_forest++;
  if(d.cost<d.bad){counts.strict_below_bad_star_cost++;if(examples.length<5)examples.push({old:es.map(e=>E[e]),new:ws.map(w=>W[w]),core_pairs:P.length,bad_stars:d.bad,exact_cost:d.cost})}
  hist[d.cost]=(hist[d.cost]||0)+1;
 }
 return {cases:5000,counts,cost_histogram:hist,examples};
}
console.log(JSON.stringify(run(), null, 2));
