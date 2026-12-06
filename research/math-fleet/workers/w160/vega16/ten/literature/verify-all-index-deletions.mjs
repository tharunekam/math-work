import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
function vega(i){let k=3*i-1,edges=[];for(let u=0;u<k;u++){for(let v=u+1;v<k;v++)if(v-u>=i&&v-u<2*i)edges.push([u,v]);for(let t of u<i?[0,3]:u<2*i?[1,4]:[2,5])edges.push([u,k+t]);}for(let j=0;j<6;j++){edges.push([k+j,k+(j+1)%6],[k+j,k+6+j%2]);}edges.push([k+6,k+7]);return {n:k+8,edges};}
function exhaust(mask,original,target,deleted) {
  const active=Array.from({length:16},(_,i)=>i).filter(i=>mask>>i&1);
  const source=Array.from({length:16},()=>[]);
  for(const [i,j] of original)if((mask>>i&1)&&(mask>>j&1)){source[i].push(j);source[j].push(i)}
  const vertices=Array.from({length:target.n},(_,i)=>i).filter(i=>i!==deleted);
  const neighbors=Array.from({length:target.n},()=>new Set);
  for(const [x,y] of target.edges)if(x!==deleted&&y!==deleted){neighbors[x].add(y);neighbors[y].add(x)}
  const domains=Array.from({length:16},()=>vertices),used=Array(16).fill(-1);
  let checked=0;
  function solve(ds) {
    checked++;
    let u=-1;
    for(const a of active)if(used[a]<0&&(u<0||ds[a].length<ds[u].length||ds[a].length===ds[u].length&&source[a].length>source[u].length))u=a;
    if(u<0)return used.slice();
    for(const x of ds[u]){
      if(!source[u].every(v=>used[v]<0||neighbors[x].has(used[v])))continue;
      const next=ds.slice();
      next[u]=[x];
      const queue=[u];let possible=true;
      while(possible&&queue.length) {
        const a=queue.pop(), allowed=new Set;
        for(const j of next[a])for(const y of neighbors[j])allowed.add(y);
        for(const v of source[a]) {
          const filtered=next[v].filter(y=>allowed.has(y));
          if(!filtered.length){possible=false;break}
          if(filtered.length<next[v].length){next[v]=filtered;queue.push(v)}
        }
      }
      if(!possible)continue;
      used[u]=x;
      const map=solve(next);
      used[u]=-1;
      if(map)return map;
    }
    return null;
  }
  return {map:solve(domains),searched:checked};
}
const masks=read('./deletion-chromatic-barrier.json').three_colorable.map(x=>x.mask);
const config=read('./all-index-deletions.json'),original=read('./both-representatives.json').registered_edges;
const host=vega(config.absorbing_index);
const results=masks.map(mask=>({mask,...exhaust(mask,original,host,config.deleted)}));
assert.equal(host.n,58);assert.equal(config.deleted,50);assert.deepEqual(results,config.negative_searches);assert(results.every(x=>x.map===null));
console.log(JSON.stringify(results));
