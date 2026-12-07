import {readFileSync} from 'node:fs';
import {physicalAdj} from './verify-pole-physical-skeleton.mjs';
import {popcount} from './verify-balanced-pentagon-pairs.mjs';

function canonicalWord(mask,adj) {
  const vs=adj.map((_,i)=>i).filter(i=>(mask>>i)&1),n=vs.length,nei=vs.map(i=>vs.map((j,k)=>(adj[i]>>j&1)?k:-1).filter(k=>k>=0));
  function refine(colors) {
    for(;;){const keys=nei.map((ls,i)=>[colors[i],...ls.map(j=>colors[j]).sort((a,b)=>a-b)].join(',')),
      names=[...new Set(keys)].sort(),fresh=keys.map(s=>names.indexOf(s));
      if(names.length===new Set(colors).size)return fresh;
      colors=fresh;
    }
  }
  function search(colors) {colors=refine(colors);const cells=new Map;
    for(let v=0;v<n;v++){const c=colors[v];if(!cells.has(c))cells.set(c,[]);cells.get(c).push(v);}
    const remaining=[...cells].filter(([,a])=>a.length>1).sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);
    if(!remaining.length){const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>colors[a]-colors[b]);let w='';for(let i=0;i<n;i++)for(let j=0;j<i;j++)w+=(adj[vs[order[i]]]>>vs[order[j]])&1;return w;}
    let least;for(const v of remaining[0][1]){const child=colors.slice();child[v]=n+1;const w=search(child);if(least===undefined||w<least)least=w;}return least;
  }
  return search(nei.map(x=>x.length));
}

function verifyHomomorphismBoundary(graph, packet) {
  const target=[0,1,3,4,6,8,9,10,11,12,13,14,15], targetSet=new Set(target);
  if (graph.join()!=='2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136') throw Error('physical graph identity');
  for (const {mask,map} of packet.positive) {
    if (map.length!==16) throw Error('invalid support map');
    for (let i=0;i<16;i++) {
      if (!((mask>>i)&1)) { if(map[i]!==-1)throw Error('unexpected assignment'); continue; }
      if (!targetSet.has(map[i])) throw Error('image outside the embedded target');
      for (let j=0;j<i;j++) if (((mask>>j)&1) && ((graph[i]>>j)&1) && !((graph[map[i]]>>map[j])&1)) {
        throw Error('a source edge is lost');
      }
    }
  }
  let searchNodes=0;
  function hasHomomorphism(mask) {
    const sites=graph.map((_,i)=>i).filter(i=>(mask>>i)&1), assignment=new Array(16).fill(-1);
    function visit() {
      searchNodes++;
      let vertex=-1,domain;
      for (const i of sites) {
        if (assignment[i]!==-1) continue;
        const options=target.filter(a=>sites.every(j=>assignment[j]===-1 ||
          !((graph[i]>>j)&1) || ((graph[a]>>assignment[j])&1)));
        if (!options.length) return false;
        if (!domain || options.length<domain.length) { vertex=i; domain=options; }
      }
      if (vertex===-1) return true;
      for (const a of domain) { assignment[vertex]=a; if(visit())return true; assignment[vertex]=-1; }
      return false;
    }
    return visit();
  }
  for (const mask of packet.negative) if (hasHomomorphism(mask)) throw Error('incorrect obstruction');
  const positive=packet.positive.map(v=>v.mask), negative=packet.negative;
  for(const antichain of [positive,negative])for(const a of antichain)for(const b of antichain) {
    if (a!==b&&(a&b)===a)throw Error('redundant boundary mask');
  }
  if(new Set(positive).size!==30||new Set(negative).size!==28)throw Error('boundary size');
  const census=Array.from({length:17},()=>[0,0]),classCounts=new Map();
  for(let mask=0;mask<65536;mask++) {
    const canMap=positive.some(s=>(s&mask)===mask), excluded=negative.some(o=>(o&mask)===o);
    if (canMap===excluded) throw Error('overlap or uncovered support');
    census[popcount(mask)][+excluded]++;
    if(excluded) {
      const signature=canonicalWord(mask,graph);
      if (!classCounts.has(signature))classCounts.set(signature,{size:popcount(mask),count:0});
      classCounts.get(signature).count++;
    }
  }
  if (JSON.stringify(census)!==JSON.stringify(packet.census) ||
      census.reduce((s,r)=>s+r[1],0)!==268 || classCounts.size!==68) throw Error('complete support totals');
  const isomorphismClassesBySize={};
  for(const {size} of classCounts.values())isomorphismClassesBySize[size]=(isomorphismClassesBySize[size]??0)+1;
  return {target,positive_maximal_maps:positive.length,negative_minimal_masks:negative.length,
    exact_negative_search_nodes:searchNodes,arbitrary_weight_mappable_supports:65268,
    unmappable_supports:268,unmappable_isomorphism_classes:classCounts.size,
    unmappable_isomorphism_classes_by_size:isomorphismClassesBySize,census};
}

const packet=JSON.parse(readFileSync(new URL('./vega16-to-vega13-support-certificate.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verifyHomomorphismBoundary(physicalAdj(),packet),null,2));
