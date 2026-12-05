import assert from 'node:assert/strict';
import fs from 'node:fs';
const atlas=JSON.parse(fs.readFileSync(new URL('canonical-signed-charts.json',import.meta.url),'utf8'));
const triples=[];
for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++)triples.push([a,b,c]);
const shadow=new Map(triples.map((t,i)=>[t.join(),i]));
const summary={};
function histogram(values) {
  const result={};
  for(const v of values) result[v]=(result[v]||0)+1;
  return result;
}
for(const family of Object.values(atlas.families)) for(const ids of family.normalizedSignedCharts) {
  const lines=Array.from({length:6},(_,i)=>[2*i,2*i+1,12]).concat(ids.map(i=>atlas.endpointTriplesById[i]));
  const flags=Array(26).fill(0), graph=Array.from({length:26},()=>[]), cyclicRoots=[];
  for(let root=0;root<13;root++) {
    const rays=Array(13).fill(-1),vertical=[];
    lines.forEach((r,i)=>{
      if(!r.includes(root))return;
      const j=vertical.length;vertical.push(i);
      for(const a of r)if(a!==root)rays[a]=j;
    });
    const projected=lines.map(r=>r.includes(root)?null:r.map(x=>rays[x]).sort((a,b)=>a-b));
    const weights=Array(20).fill(0);
    for(const t of projected)if(t)weights[shadow.get(t.join())]++;
    if(weights.filter(v=>v===2).length===6)cyclicRoots.push(root);
    const matching=[];
    for(let a=0;a<6;a++)for(let b=a+1;b<6;b++){
      const profile=triples.flatMap((t,i)=>t.includes(a)&&t.includes(b)?[weights[i]]:[]).sort().join('');
      if(profile!=='0112')matching.push([a,b]);
    }
    assert.equal(matching.length,3);
    for(const [a,b] of matching){graph[vertical[a]].push(vertical[b]);graph[vertical[b]].push(vertical[a]);}
    projected.forEach((t,i)=>{if(t&&matching.some(([a,b])=>t.includes(a)&&t.includes(b)))flags[i]++;});
  }
  assert(graph.every(g=>g.length===3));
  const color=Array(26).fill(-1),queue=[0];color[0]=0;
  let bipartite=true,triangles=0;
  for(let j=0;j<queue.length;j++)for(const k of graph[queue[j]]){
    if(color[k]===-1){color[k]=1-color[queue[j]];queue.push(k);}else if(color[k]===color[queue[j]])bipartite=false;
  }
  assert.equal(queue.length,26);
  for(let i=0;i<26;i++)for(const j of graph[i])if(j>i)for(const k of graph[j])if(k>j&&graph[k].includes(i))triangles++;
  const profiles=histogram(flags);
  if(cyclicRoots.length===3) {
    assert.equal(bipartite,false);assert.equal(triangles,3);
    const zero=lines.filter((_,i)=>flags[i]===0);assert.deepEqual(zero,[cyclicRoots]);
  } else {
    assert.equal(cyclicRoots.length,13);assert(bipartite);assert.equal(triangles,0);
    assert.deepEqual(profiles,{'3':13,'9':13});
    assert(graph.every((g,i)=>g.every(j=>flags[i]!==flags[j])));
    for(let x=0;x<13;x++)assert.equal(lines.filter((r,i)=>r.includes(x)&&flags[i]===3).length,3);
  }
  const name=JSON.stringify({cyclicRoots:cyclicRoots.length,triangles,bipartite,matchingFlags:profiles});
  summary[name]=(summary[name]||0)+1;
}
console.log(JSON.stringify(summary,null,2));
