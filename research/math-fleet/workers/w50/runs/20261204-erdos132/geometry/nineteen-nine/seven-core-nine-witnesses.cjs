'use strict';
const {host}=require('./seven-core-seven-fibers.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {canonicalMetric}=require('./canonical-small-metric.cjs');

function witnesses(cell) {
  const sites=[...cell.pins,...cell.nonpins.map(r=>r.x)],marked=sites.slice(0,7);
  const length=(i,j)=>cell.dist(sites[i],sites[j]);
  const spokes=sites.map((x,i)=>marked.map((_,j)=>length(i,j)));
  const initial=new Set(cell.labels), words=new Set(), raw=new Set();
  let pairs=0, passed=0;
  for (let u=7;u<sites.length;u++) for (let v=u+1;v<sites.length;v++) {
    const palette=new Set([...initial,...spokes[u],...spokes[v],length(u,v)]);
    if (palette.size!==7) continue;
    pairs++;
    const selected=[0,1,2,3,4,5,6,u,v], id=new Map([...palette].map((x,j)=>[x,j]));
    const count=Array(7).fill(0), degree=selected.map(()=>Array(7).fill(0)), word=[];
    for(let i=0;i<9;i++) for(let j=i+1;j<9;j++) {
      const c=id.get(length(selected[i],selected[j]));
      if(c===undefined) throw Error('missing pair color');
      count[c]++;degree[i][c]++;degree[j][c]++;word.push(c);
    }
    if(degree.some(d=>d.some((x,c)=>count[c]===x))) continue;
    passed++;
    const key=word.join('');
    if(!raw.has(key)){raw.add(key);words.add(canonicalMetric(word,9));}
  }
  return {pairs,passed,words:[...words]};
}

function replay(patterns,records) {
  const out={rows:[],words:[]},all=new Set();
  for (const r of records) {
    const fields=(r.grades||[]).filter(g=>g.maximumThroughTarget>=9);
    if(!fields.length)continue;
    const pattern=patterns[r.i],h=host(pattern);
    if(!h.spec)throw Error('previously finite anchor no longer resolved');
    let pairs=0,passed=0;const local=new Set();
    for(const g of fields){
      const rec=reducePalette(g.f,h.spec.polys),c=candidates(pattern,rec,g.p,7);
      if(c.p!==g.p||c.z!==g.z)throw Error('previously certified reduction changed');
      c.nonpins=c.nonpins.filter(x=>x.fresh.length>=7-c.labels.length);
      const w=witnesses(c);pairs+=w.pairs;passed+=w.passed;
      for(const word of w.words){local.add(word);all.add(word);}
    }
    out.rows.push({i:r.i,fields:fields.length,pairs,passed,words:local.size});
  }
  out.words=[...all].sort();return out;
}
module.exports={witnesses,replay};
