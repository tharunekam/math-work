// Run from the repository's checks directory, next to the parent field constructor.
const {fieldChart} = require(process.argv[2] || '../verify_bose_four_difference_fibres');
const assert = (p, text) => { if (!p) throw Error(text); };

function checkParent(parent) {
  const sums = new Set();
  for (let i=0; i<parent.length; ++i) for (let j=i; j<parent.length; ++j)
    for (let k=j; k<parent.length; ++k) {
      const sum = parent[i]+parent[j]+parent[k];
      assert(!sums.has(sum), 'parent triple collision');
      sums.add(sum);
    }
  return sums.size;
}

function tripleTable(sites) {
  const out = new Map();
  for (let i=0; i<sites.length; ++i) for (let j=i+1; j<sites.length; ++j)
    for (let k=j+1; k<sites.length; ++k) {
      const t = [sites[i],sites[j],sites[k]];
      out.set(t[0]+t[1]+t[2],t);
    }
  return out;
}

function allowed(sum, root, layer, role) {
  // Different, predetermined forbidden labels for every original root and role.
  return (sum+7*root+13*layer+5*role)%23 !== 0;
}

function pairOptions(roots, layer, offsets, triples) {
  const origins = new Map();
  let goodLabels = 0;
  for (const x of triples.keys()) {
    const leaves = offsets.flatMap(off => triples.get(x+off) || []);
    if (leaves.length!==3*offsets.length || new Set(leaves).size!==leaves.length) continue;
    ++goodLabels;
    for (let i=0; i<roots.length; ++i) {
      if (!offsets.every((off,j)=>allowed(x+off,roots[i],layer,j))) continue;
      const t = x+roots[i];
      if (!origins.has(t)) origins.set(t,[]);
      origins.get(t).push({i,leaves});
    }
  }
  const options = new Map();
  let pairs=0;
  for (const [t,recs] of origins) for (let i=0;i<recs.length;++i)
    for(let j=i+1;j<recs.length;++j) {
      const a=recs[i], b=recs[j], union=[...a.leaves,...b.leaves];
      if(new Set(union).size!==union.length) continue;
      const ids=[a.i,b.i].sort((x,y)=>x-y).join(',');
      if(!options.has(ids)) options.set(ids,{origin:t,assignments:[a,b]});
      ++pairs;
    }
  return {options,pairs,goodLabels};
}

const q=149;
const {logs} = fieldChart(q,3);
const parent = [...logs].sort((a,b)=>a-b);
const triplesChecked = checkParent(parent);
const roots = parent.slice(0,17);
let first, success=0, pairIncidences=0, disjointPatterns=0;
const donors=[parent.slice(17,83),parent.slice(83)];
const tables=donors.map(tripleTable);
for(let d=1;d<=96;++d) {
  const offsets=[[0,d*d+2*d],[0,5*d*d+3*d]];
  const layer=tables.map((table,i)=>pairOptions(roots,i,offsets[i],table));
  pairIncidences+=layer.reduce((s,l)=>s+l.pairs,0);
  disjointPatterns+=layer.reduce((s,l)=>s+l.goodLabels,0);
  for(const [ids,a] of layer[0].options) {
    const b=layer[1].options.get(ids);
    if(!b) continue;
    const selected=ids.split(',').map(Number).map(i=>roots[i]);
    const all=[...selected];
    for(const [i,rec] of [a,b].entries()) for(const {i:j,leaves} of rec.assignments){
      for(let pos=0;pos<offsets[i].length;++pos){
        const triple=leaves.slice(3*pos,3*pos+3), label=triple.reduce((s,v)=>s+v,0);
        assert(label+roots[j]===rec.origin+offsets[i][pos], 'physical total');
        assert(allowed(label,roots[j],i,pos),'personal exclusion');
        all.push(...triple);
      }
    }
    assert(new Set(all).size===all.length,'global disjointness');
    ++success;
    if(!first) first={d, offsets, roots:selected, origins:[a.origin,b.origin],distinctSites:all.length,
      witnesses:[a,b].map(l=>l.assignments.map(x=>({root:roots[x.i],leaves:x.leaves})))};
  }
}
assert(success>0,'no simultaneous multi-shell example');
const singleTable=tripleTable(parent.slice(17));
const single=pairOptions(roots,0,[0,6,27],singleTable);  // d=3 at (0,2d,3d²).
assert(single.pairs>0,'no three-choice examples');
console.log(JSON.stringify({prime:q,triplesChecked,rootCount:roots.length,donorSizes:donors.map(x=>x.length),
  parametersTested:96,disjointPatterns,pairIncidences,simultaneousRootPairs:success,first,
  threeChoice:{offsets:[0,6,27],disjointPatterns:single.goodLabels,twoRootOrigins:single.pairs}},null,2));
