function balancedRows(n,rows) {
  let left=rows.length, right=rows.length;
  const a=Array(n), b=Array(n), edges=[];
  rows.forEach(([i,j,k,l],t) => { a[i]=a[j]=t; b[k]=b[l]=t; });
  function edge(u,v,marked) { edges.push({u,v,marked,c:-1}); }
  for(let z=0;z<n;z++) edge(a[z]??left++, b[z]??right++, true);
  for(let t=0;t<rows.length;t++) edge(t,t,false);
  const side=Math.max(left,right);
  const degA=Array(side).fill(0), degB=Array(side).fill(0);
  for(const e of edges) {degA[e.u]++;degB[e.v]++;}
  const gapsA=[],gapsB=[];
  for(let v=0;v<side;v++) {
    for(let d=degA[v];d<3;d++) gapsA.push(v);
    for(let d=degB[v];d<3;d++) gapsB.push(v);
  }
  for(let j=0;j<gapsA.length;j++) edge(gapsA[j],gapsB[j],false);
  const around=Array.from({length:2*side},()=>[]);
  edges.forEach((e,i)=>{e.v+=side;around[e.u].push(i);around[e.v].push(i);});
  for(let c=0;c<3;c++) {
    const at=new Map();
    function augment(u,seen) {
      for(const i of around[u]) {
        const e=edges[i]; if(e.c!==-1 || seen.has(e.v)) continue;
        seen.add(e.v);
        if(!at.has(e.v) || augment(edges[at.get(e.v)].u,seen)) {at.set(e.v,i);return true;}
      }
      return false;
    }
    for(let u=0;u<side;u++) if(!augment(u,new Set())) throw Error('regular bipartite matching');
    for(const i of at.values()) edges[i].c=c;
  }
  const bad=()=>around.flatMap((inc,v)=>
    new Set(inc.map(i=>edges[i].c)).size===inc.length ? [] : [v]);
  function transfer(i,j,need,frozen) {
    const flips=new Set();
    edges.forEach((e,k)=>{if(!frozen.has(k)&&(e.c===i||e.c===j))flips.add(k);});
    const swap=k=>{edges[k].c=edges[k].c===i ? j : i;};
    while(need && flips.size) {
      const start=flips.values().next().value, comp=[], todo=[start];flips.delete(start);
      while(todo.length) {
        const k=todo.pop(), e=edges[k];comp.push(k);
        for(const v of [e.u,e.v]) for(const h of around[v]) if(flips.delete(h)) todo.push(h);
      }
      const weight=k=>edges[k].marked?(edges[k].c===i?1:-1):0;
      const net=comp.reduce((x,k)=>x+weight(k),0);
      if(net<=0) continue;
      if(net<=need) {comp.forEach(swap);need-=net;continue;}
      const members=new Set(comp);
      const endpoints=comp.flatMap(k=>[edges[k].u,edges[k].v]);
      let v=endpoints.find(z=>around[z].filter(h=>members.has(h)).length===1)??edges[start].u;
      let prefix=0;
      while(prefix!==need) {
        const k=around[v].find(h=>members.has(h)); if(k===undefined) throw Error('path');
        members.delete(k);const e=edges[k];prefix+=weight(k);swap(k);v=e.u===v?e.v:e.u;
      }
      need=0;
    }
    if(need) throw Error('unmet transfer');
  }
  const target=[0,1,2].map(i=>Math.floor(n/3)+(i<n%3?1:0));
  for(let round=0;round<2;round++) {
    const counts=target.map((_,i)=>edges.filter(e=>e.marked&&e.c===i).length);
    const i=counts.findIndex((x,c)=>x>target[c]), j=counts.findIndex((x,c)=>x<target[c]);
    if(i<0) break;
    const need=Math.min(counts[i]-target[i],target[j]-counts[j]);
    if(round===1 && need<7) {edges.filter(e=>e.marked&&e.c===i).slice(0,need).forEach(e=>e.c=j);}
    else {
      const frozen=new Set(bad().flatMap(v=>around[v]));transfer(i,j,need,frozen);
    }
  }
  const col=edges.slice(0,n).map(e=>e.c);
  if(!target.every((v,i)=>v===col.filter(c=>c===i).length)) throw Error('balance');
  const losses=rows.filter(([u,v,w,x])=>
    col[u]===col[v] || col[w]===col[x] ||
    (col[u]+col[v]!==col[w]+col[x])).length;
  if(losses>14) throw Error('row loss');
  return losses;
}

let seed=71993;
function random() {seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
function permutation(n) {
  const v=Array.from({length:n},(_,i)=>i);
  for(let i=n-1;i;i--) {const j=Math.floor(random()*(i+1));[v[i],v[j]]=[v[j],v[i]];}
  return v;
}
let cases=0, rowCount=0, maxLoss=0;
for(let n=11;n<=90;n++) for(let run=0;run<8;run++) {
  const pos=permutation(n), neg=permutation(n);
  const count=Math.floor((n/2)*(0.7+0.3*random()));
  const rows=Array.from({length:count},(_,i)=>[pos[2*i],pos[2*i+1],neg[2*i],neg[2*i+1]]);
  maxLoss=Math.max(maxLoss,balancedRows(n,rows));cases++;rowCount+=count;
}

console.log({cases, rowCount, maxLoss});
