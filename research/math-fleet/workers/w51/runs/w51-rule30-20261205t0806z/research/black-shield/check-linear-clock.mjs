import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';

function allPaths(n,graph) {
  const paths=Array.from({length:n},()=>Array(n).fill(null));
  for(let a=0;a<n;a++) {
    const queue=[a];paths[a][a]=[a];
    for(let i=0;i<queue.length;i++) {
      const v=queue[i];
      for(let w=0;w<n;w++)if((graph&(1<<(n*v+w))) && !paths[a][w]) {
        paths[a][w]=[...paths[a][v],w];queue.push(w);
      }
    }
  }
  return paths;
}
function choices(n,graph) {
  const paths=allPaths(n,graph), used=new Set(), witnesses=[];
  for(let v=0;v<n;v++) {
    if(used.has(v))continue;
    const group=Array.from({length:n},(_,i)=>i).filter(w=>paths[v][w]&&paths[w][v]);
    group.forEach(w=>used.add(w));
    const loops=group.filter(w=>graph&(1<<(v*n+w))).map(w=>[v,...paths[w][v]]);
    if(!loops.length)continue;
    loops.sort((a,b)=>a.length-b.length);
    const cycle=loops[0],p=cycle.length-1,m=group.length,h=m-1;
    assert.ok(0<p && p<=m);
    function route(a,t) {
      const path=paths[a][v],d=path.length-1;
      return t<d ? path[t] : cycle[(t-d)%p];
    }
    for(const a of group)for(const b of group) {
      if(!(graph&(1<<(n*a+b))))continue;
      for(let j=0;j<h+p;j++) {
        const t=j+1,l=route(a,t),r=route(b,j);
        if(l===r)continue;
        const one=Array.from({length:t+1},(_,i)=>route(a,i));
        const two=[a,...Array.from({length:t},(_,i)=>route(b,i))];
        const A=[...one,...paths[l][a].slice(1)],B=[...two,...paths[r][a].slice(1)];
        const left=[...A,...B.slice(1)],right=[...B,...A.slice(1)];
        assert.equal(left.length,right.length);
        assert.equal(left[t],l);assert.equal(right[t],r);
        const stride=left.length-1;
        assert.ok(stride<6*m && t<2*m && t<stride);
        for(const tape of [left,right]) {
          assert.equal(tape[0],a);assert.equal(tape.at(-1),a);
          for(let z=0;z<stride;z++)assert.ok(graph&(1<<(n*tape[z]+tape[z+1])));
        }
        witnesses.push({l,r,stride,offset:t,component:m});
      }
    }
  }
  return witnesses;
}
const result=[];
for(let n=1;n<=4;n++) {
  let split=0,coherent=0,longest=0,offset=0;
  for(let graph=0;graph<2**(n*n);graph++) {
    const ws=choices(n,graph);
    for(let label=0;label<2**n;label++) {
      let best=null;
      for(const w of ws)
        if((((label>>w.l)^(label>>w.r))&1) && (!best || w.stride<best.stride))best=w;
      if(best){split++;longest=Math.max(longest,best.stride);offset=Math.max(offset,best.offset)}
      else coherent++;
    }
  }
  result.push({n,split,coherent,longest_shortest_constructed_stride:longest,maximum_selected_offset:offset});
}
const previous=JSON.parse(await readFile(new URL('./bounded-clock-census.json',import.meta.url),'utf8')).counts;
assert.deepEqual(result.map(r=>[r.n,r.split,r.coherent]),previous.map(r=>[r.n,r.split,r.coherent]));
console.log(JSON.stringify(result));
