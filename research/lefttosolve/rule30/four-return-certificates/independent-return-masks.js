'use strict';
// Each transition emits the initial B bit at the west end of its local word.
function initialGraph(d,component) {
  const total=2**(d-1), edges=[];
  for(let word=0;word<2*total;word++) {
    let a=0,b=word;
    for(let k=0;k<d;k++){a^=(a|b)<<1;b^=a|(b<<1);}
    if(!(a&(1<<d)))edges.push([word%(total),Math.floor(word/2),word&1]);
  }
  let live=new Set(Array.from({length:total},(_,i)=>i));
  while(true) {
    const indeg=new Set(),outdeg=new Set();
    for(const [u,v] of edges)if(live.has(u)&&live.has(v)){outdeg.add(u);indeg.add(v);}
    const next=new Set([...live].filter(u=>indeg.has(u)&&outdeg.has(u)));
    if(next.size===live.size)break;live=next;
  }
  const order=[...live],idx=new Map(order.map((v,i)=>[v,i]));
  const transitions=order.map(()=>[0n,0n]);
  for(const [u,v,b] of edges)if(idx.has(u)&&idx.has(v))transitions[idx.get(u)][b]|=1n<<BigInt(idx.get(v));
  if(component===undefined)return transitions;
  const reach=transitions.map((w,i)=>w[0]|w[1]|(1n<<BigInt(i)));
  for(let k=0;k<reach.length;k++)for(let i=0;i<reach.length;i++)if(reach[i]&(1n<<BigInt(k)))reach[i]|=reach[k];
  const comp=[];
  const rem=new Set(transitions.keys());
  while(rem.size){const u=[...rem][0];const C=[...rem].filter(i=>(reach[u]&(1n<<BigInt(i)))&&(reach[i]&(1n<<BigInt(u))));for(const i of C)rem.delete(i);
    const cm=C.reduce((v,i)=>v|(1n<<BigInt(i)),0n);if(C.length===1&&!((transitions[u][0]|transitions[u][1])&cm))continue;
    const t=C.map(i=>transitions[i].map(w=>C.reduce((a,j,h)=>(w&(1n<<BigInt(j)))?a|(1n<<BigInt(h)):a,0n)));
    comp.push(t);
  }
  comp.sort((a,b)=>b.length-a.length);
  if(component<0)return comp;
  return comp[component];
}
function maskGraph(d,cap,component) {
  const g=initialGraph(d,component),all=(1n<<BigInt(g.length))-1n,to=[[],[]],cache=new Map;
  function step(S){
    if(cache.has(S))return cache.get(S);
    const dst=[0n,0n];
    for(let j=0;j<g.length;j++)if(S&(1n<<BigInt(j))){dst[0]|=g[j][0];dst[1]|=g[j][1];}
    cache.set(S,dst);return dst;
  }
  const states=[[all]],idx=new Map([[all.toString(),0]]);
  for(let i=0;i<states.length;i++) {
    for(let b=0;b<=1;b++) {
      const bag=[];
      for(const S of states[i]){const [u,v]=step(S);if(b)bag.push(u,v);else bag.push(u|v);}
      if(bag.includes(0n)){to[b][i]=-1;continue;}
      const unique=[...new Set(bag)];
      const min=unique.filter(x=>!unique.some(y=>x!==y&&(x&y)===y)).sort((x,y)=>x<y?-1:1);
      const key=min.join(',');
      if(!idx.has(key)){idx.set(key,states.length);states.push(min);if(states.length>cap)throw Error('cap '+d);}
      to[b][i]=idx.get(key);
    }
  }
  return {gsize:g.length,to,states};
}

function certify(d,which,p,q) {
  const {gsize,to,states}=maskGraph(d,1500,which),N=states.length;
  // An integer potential proves the proposed upper cycle mean. Each edge
  // of weight b changes the potential by at least q*b-p.
  let V=Array(N).fill(0),settled=false;
  for(let t=0;t<=N;t++){
    let changed=false;
    for(let i=0;i<N;i++)for(let b=0;b<2;b++){
      const j=to[b][i];
      if(j>=0&&V[i]+q*b-p>V[j]){V[j]=V[i]+q*b-p;changed=true;}
    }
    if(!changed){settled=true;break;}
  }
  if(!settled)throw Error('proposed mean too small');
  const adj=Array.from({length:N},()=>[]),live=new Set(V.keys());
  for(let i=0;i<N;i++)for(let b=0;b<2;b++){
    const j=to[b][i];if(j<0)continue;
    const slack=V[j]-V[i]-q*b+p;
    if(slack<0)throw Error('invalid upper potential');
    if(slack===0)adj[i].push([j,b]);
  }
  // A cycle of equality edges attains the proposed mean. All states were
  // generated from the initial full vertex set, so this cycle is reachable.
  for(;;){
    const indeg=new Set();
    for(const i of live)for(const [j] of adj[i])if(live.has(j))indeg.add(j);
    const drop=[...live].filter(i=>!indeg.has(i)||!adj[i].some(([j])=>live.has(j)));
    if(!drop.length)break;for(const i of drop)live.delete(i);
  }
  if(!live.size)throw Error('no tight cycle');
  let i=[...live][0];const seen=new Map(),trace=[];
  while(!seen.has(i)){seen.set(i,trace.length);const [j,b]=adj[i].find(([j])=>live.has(j));trace.push(b);i=j;}
  const cycle=trace.slice(seen.get(i));
  if(q*cycle.reduce((v,b)=>v+b,0)!==p*cycle.length)throw Error('cycle weight');
  return {component_vertices:gsize,reachable_mask_states:N,maximum_density:[p,q],
    potential_span:Math.max(...V)-Math.min(...V),attaining_periodic_mask:cycle.join('')};
}
function allResults(){
  const expected={4:[1,3],7:[2,15],8:[3,16]},ans=[];
  for(const [key,[p,q]] of Object.entries(expected)){
    const d=Number(key),C=initialGraph(d,-1);
    let rows=C.map((c,j)=>{
      const internal=c.reduce((a,row)=>a+row.reduce((k,w)=>{
        let t=w;while(t){k++;t&=t-1n;}return k;
      },0),0);
      const split=internal>c.length;
      const result=certify(d,j,split?p:0,split?q:1);
      return {...result,component_edges:internal};
    });
    if(rows.filter(r=>r.component_edges>r.component_vertices).length!==1)throw Error('branching components');
    ans.push({lag:d,components:rows});
  }
  return ans;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(allResults(),null,2));
