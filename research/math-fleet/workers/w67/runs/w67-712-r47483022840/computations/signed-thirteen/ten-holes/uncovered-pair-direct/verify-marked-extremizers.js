// The missing link pairs are ordinary simple graphs on the eight core points.
// At least 13 missing pairs is handled by the analytic tetrahedron count.
const SIZE = 8;
const MAX_MISSING = 12;
function popcount(mask) {
  let count = 0;
  while (mask) {
    mask &= mask - 1;
    count++;
  }
  return count;
}
function pairIndex(a, b) {
  if (a > b) return pairIndex(b, a);
  return b * (b - 1) / 2 + a;
}
function adjacency(n, code) {
  const graph = Array(n).fill(0);
  for (let b = 1; b < n; b++) {
    for (let a = 0; a < b; a++) {
      if ((code >>> pairIndex(a,b)) & 1) {
        graph[a] |= 1 << b;
        graph[b] |= 1 << a;
      }
    }
  }
  return graph;
}
function enumerateSharp(codes) {
  const triples = [], tripleId = new Map(), fours = [];
  for (let a = 0; a < SIZE; a++)
    for (let b = 0; b < a; b++)
      for (let c = 0; c < b; c++) {
        tripleId.set(1 << a | 1 << b | 1 << c,triples.length);
        triples.push([a,b,c]);
      }
  for (let mask = 0; mask < 1 << SIZE; mask++) {
    if (popcount(mask) !== 4) continue;
    const faces = [];
    for (let v = 0; v < SIZE; v++)
      if ((mask >>> v) & 1) faces.push(tripleId.get(mask ^ (1 << v)));
    fours.push(faces);
  }
  let nodes = 0, packingPrunes = 0;
  const solutions = new Map();
  let found = new Set();
  function enumerateHittingSets(clauses,budget,chosen) {
    nodes++;
    if (budget < 0) return;
    if (clauses.length === 0) {
      if (budget !== 0) throw Error("Found a 73-edge example");
      found.add(chosen.slice().sort((a,b) => a-b).join(","));
      return;
    }
    const frequency = Array(triples.length).fill(0);
    for (const row of clauses) for (const face of row) frequency[face]++;
    const weight = row => row.reduce((sum,t) => sum+frequency[t],0);
    const ordered = clauses.slice().sort((a,b) => weight(a)-weight(b));
    const used = new Set();
    let disjoint = 0;
    for (const row of ordered) {
      if (row.some(t => used.has(t))) continue;
      if (++disjoint > budget) {
        packingPrunes++;
        return false;
      }
      for (const face of row) used.add(face);
    }
    const branch = ordered[0].slice().sort((a,b) => frequency[b]-frequency[a]);
    for (const t of branch) enumerateHittingSets(clauses.filter(row => !row.includes(t)),budget-1,[...chosen,t]);
  }
  const records = [];
  for (const code of codes) {
    const graph = adjacency(SIZE,code);
    const m = popcount(code);
    const allowed = triples.map(([a,b,c]) =>
      Boolean((graph[a] & (1 << b | 1 << c)) || (graph[b] & (1 << c)))
    );
    const potential = allowed.filter(Boolean).length;
    const tetrahedra = fours.filter(row => row.every(t => allowed[t]));
    const before = nodes;
    found = new Set();
    enumerateHittingSets(tetrahedra, potential - (16 + 2*m), []);
    if (found.size) {
      const ordinaryCores = [...found].map(key => {
        const removed = new Set(key.length ? key.split(",").map(Number) : []);
        return triples.filter((_,i) => allowed[i] && !removed.has(i))
          .map(triple => triple.reduce((mask,i) => mask | (1 << i),0))
          .sort((a,b) => a-b);
      });
      solutions.set(code, ordinaryCores);
    }
    records.push([code,m,potential,tetrahedra.length,nodes-before,found.size]);
  }
  return {nodes,packingPrunes,records,solutions:[...solutions]};
}

function enumerateSecondLinks(first){
 const out=[];let nodes=0;
 for(const [code,cores] of first)for(const core of cores) {
   const m=popcount(code),sets=new Set();const blocks=core.map(mask=>{
     const vs=[];for(let i=0;i<8;i++)if((mask>>>i)&1)vs.push(i);
     return [pairIndex(vs[0],vs[1]),pairIndex(vs[0],vs[2]),pairIndex(vs[1],vs[2])];});
   function visit(rows,chosen){nodes++;if(!rows.length){if(popcount(chosen)!==m)throw Error("unexpected stronger link");sets.add(chosen);return;}
     const remaining=m-popcount(chosen);if(remaining===0)return;
     const freq=Array(28).fill(0);for(const row of rows)for(const p of row)freq[p]++;
     const ordered=rows.slice().sort((a,b)=>a.reduce((s,p)=>s+freq[p],0)-b.reduce((s,p)=>s+freq[p],0));
     let used=0,lb=0;for(const r of ordered){const mask=r.reduce((a,p)=>a|1<<p,0);if(!(mask&used)){used|=mask;if(++lb>remaining)return;}}
     for(const p of ordered[0])visit(rows.filter(r=>!r.includes(p)),chosen|1<<p);}
   visit(blocks,0);if(!sets.has(code))throw Error("missing original link");
   out.push({code,core,links:[...sets].sort((a,b)=>a-b)});
 }
 return {nodes,cases:out,raw:out.reduce((s,v)=>s+v.links.length,0)};
}
function classifyTwinCores(records){
 function permutations(values){if(!values.length)return [[]];return values.flatMap((v,i)=>permutations(values.filter((_,j)=>j!==i)).map(rest=>[v,...rest]));}
 const permutations8=permutations([0,1,2,3,4,5,6,7]);const byGraph=new Map();for(const r of records){if(r.links.length!==1||r.links[0]!==r.code)throw Error("extremizer has an alternative link");if(!byGraph.has(r.code))byGraph.set(r.code,[]);byGraph.get(r.code).push(r.core);}
 const types=[];
 for(const [code,cores] of byGraph){
   const pair=(a,b)=>a<b?b*(b-1)/2+a:a*(a-1)/2+b;
   const automorphisms=permutations8.filter(p=>{for(let j=1;j<8;j++)for(let i=0;i<j;i++)if(((code>>pair(i,j))&1)!==((code>>pair(p[i],p[j]))&1))return false;return true;});
   const keys=new Map(cores.map(c=>[c.join(","),c]));const seen=new Set();
   for(const core of cores){if(seen.has(core.join(",")))continue;const orbit=new Set();for(const p of automorphisms){const image=core.map(t=>{let m=0;for(let i=0;i<8;i++)if(t>>i&1)m|=1<<p[i];return m;}).sort((a,b)=>a-b).join(",");if(!keys.has(image))throw Error("missing isomorphic positive");orbit.add(image);seen.add(image);}
     types.push({code,core,graph_automorphisms:automorphisms.length,core_orbit:orbit.size,labelled_core_graphs:40320*orbit.size/automorphisms.length});
   }
 }return types;
}
function extendMarkedTwins(parent, target, previousMarkedCap, previousOrdinaryCap) {
  const n = parent.n, core = parent.core, link = parent.link, pairs = [];
  const index = Array.from({length:n},() => Array(n).fill(-1));
  const pop = x => { let count = 0; while(x) { x &= x-1; count++; } return count; };
  for(let j=1;j<n;j++) for(let i=0;i<j;i++){
    index[i][j]=index[j][i]=pairs.length; pairs.push([i,j]);
  }
  const triangles = core.map(mask => {
    const [a,b,c] = Array.from({length:n},(_,i)=>i).filter(i => mask>>i&1);
    return [index[a][b],index[a][c],index[b][c]];
  });
  const oldLinkCount = link.reduce((sum,a)=>sum+pop(a),0)/2;
  const oldEdges = core.length+2*oldLinkCount, needed = target-oldEdges;
  const oldDegrees = link.map((neighbors,i) => 2*pop(neighbors)+core.filter(t=>t>>i&1).length);
  const found=[], stats={trees:0,nodes:0};
  for(let to=0;to<1<<n;to++){
    const t=pop(to), presentPairs=needed-2*t;
    const budget=pairs.length-presentPairs;
    if(presentPairs<0 || budget<0 || oldLinkCount+t<target-previousOrdinaryCap) continue;
    const upper=oldDegrees.map((d,i)=>n-1-(target-previousMarkedCap-d-2*((to>>i)&1)));
    if(upper.some(x=>x<0)) continue;
    const initial=Array(pairs.length).fill(-1); // -1 undecided, 0 retained, 1 omitted
    for(let i=0;i<pairs.length;i++){
      const [a,b]=pairs[i];
      if((to>>a&1)&&(to>>b&1)&&(link[a]>>b&1))initial[i]=1;
    }
    stats.trees++;
    function visit(state) {
      stats.nodes++;let omitted=0,unknown=0;const deg=Array(n).fill(0);
      for(let i=0;i<pairs.length;i++) {
        if(state[i]<0)unknown++;
        if(state[i]===1){omitted++;const [a,b]=pairs[i];deg[a]++;deg[b]++;}
      }
      if(omitted>budget || omitted+unknown<budget || deg.some((d,i)=>d>upper[i]))return;
      for(let i=0;i<pairs.length;i++)if(state[i]<0) {
        const [a,b]=pairs[i];
        if(budget===omitted||deg[a]===upper[a]||deg[b]===upper[b]){state[i]=0;unknown--;}
      }
      if(omitted+unknown<budget)return;
      const rows=[];
      for(const tri of triangles){
        if(tri.some(p=>state[p]===1))continue;
        const row=tri.filter(p=>state[p]<0);
        if(row.length===0)return;
        rows.push(row);
      }
      if(!rows.length && !unknown){
        if(omitted!==budget)return;
        const newCore=core.slice(),newLink=link.map((v,i)=>v|((to>>i&1)<<n));
        newLink.push(to);
        for(let i=0;i<pairs.length;i++)if(state[i]===0){
          const [a,b]=pairs[i];newCore.push(1<<n|1<<a|1<<b);
        }
        found.push({n:n+1,core:newCore.sort((a,b)=>a-b),link:newLink});
        return;
      }
      if(!rows.length){
        const i=state.indexOf(-1);const keep=state.slice();keep[i]=0;visit(keep);
        const omit=state.slice();omit[i]=1;visit(omit);return;
      }
      rows.sort((a,b)=>a.length-b.length);
      const used=new Set();let lower=0;
      for(const row of rows){
        if(row.some(v=>used.has(v)))continue;
        if(++lower+omitted>budget)return;
        for(const p of row)used.add(p);
      }
      // A unique branch records the first omitted pair in this unhit triangle.
      const partial=state.slice();
      for(const i of rows[0]){
        const child=partial.slice();child[i]=1;visit(child);partial[i]=0;
      }
    }
    visit(initial);
  }
  return {stats,found};
}
function canonicalTwinParent(parent) {
  const {n,core,link}=parent;
  const set=new Set(core), vs=Array.from({length:n},(_,i)=>i);
  function refine(parts){
    for(;;){
      const cell=Array(n);parts.forEach((c,i)=>c.forEach(v=>cell[v]=i));
      const result=[];
      for(const block of parts){
        const groups=new Map();
        for(const v of block){
          const linkCounts=Array(parts.length).fill(0);
          for(const w of vs)if(link[v]>>w&1)linkCounts[cell[w]]++;
          const triples=Array(parts.length*parts.length).fill(0);
          for(const mask of core)if(mask>>v&1){const other=vs.filter(w=>w!==v&&(mask>>w&1));
            const a=cell[other[0]],b=cell[other[1]];
            triples[Math.min(a,b)*parts.length+Math.max(a,b)]++;
          }
          const signature=linkCounts.join(",")+";"+triples.join(",");
          if(!groups.has(signature))groups.set(signature,[]);
          groups.get(signature).push(v);
        }
        for(const key of [...groups.keys()].sort())result.push(groups.get(key));
      }
      if(result.length===parts.length)return result;
      parts=result;
    }
  }
  function areTwins(a,b){
    if((link[a]^link[b])&~(1<<a|1<<b))return false;
    return core.every(mask=>{
      if(((mask>>a)^(mask>>b))&1)return set.has(mask^(1<<a|1<<b));
      return true;
    });
  }
  function label(parts){
    parts=refine(parts);
    const at=parts.findIndex(p=>p.length>1);
    if(at<0){
      const order=parts.flat(), rename=mask=>order.reduce((m,v,i)=>m|((mask>>v&1)<<i),0);
      const newLink=order.map(v=>rename(link[v])), newCore=core.map(rename).sort((a,b)=>a-b);
      return {key:newLink.join(",")+"|"+newCore.join(","),n,core:newCore,link:newLink};
    }
    let best;const tested=[];
    for(const x of parts[at]){
      if(tested.some(v=>areTwins(v,x)))continue;
      tested.push(x);
      const child=label([...parts.slice(0,at),[x],parts[at].filter(y=>y!==x),...parts.slice(at+1)]);
      if(!best||child.key<best.key)best=child;
    }
    return best;
  }
  return label([vs]);
}

function verifyFamily(parent, expected) {
  const {n,core,link} = parent;
  const edges = new Set(core);
  for (let b=1;b<n;b++) for (let a=0;a<b;a++) if ((link[a] >>> b) & 1) {
    edges.add((1<<a)|(1<<b)|(1<<n));
    edges.add((1<<a)|(1<<b)|(1<<(n+1)));
  }
  if (edges.size !== expected) throw Error("Wrong ordinary count");
  for (const edge of edges)
    if (popcount(edge)!==3 || ((edge >>> n)&3)===3) throw Error("Invalid marked family");
  for (let q=0;q<(1<<(n+2));q++) {
    if (popcount(q)!==4) continue;
    const verts=Array.from({length:n+2},(_,i)=>i).filter(i=>(q>>>i)&1);
    if (verts.every(i=>edges.has(q^(1<<i)))) throw Error("Tetrahedron in claimed family");
  }
}
function replay(codes) {
  const ground=enumerateSharp(codes);
  const second=enumerateSecondLinks(ground.solutions);
  const sharp=classifyTwinCores(second.cases);
  let parents=sharp.map(x=>{
    const missing=adjacency(8,x.code);
    return {n:8,core:x.core,link:missing.map((row,i)=>(~row)&255&~(1<<i))};
  });
  const summary={ten:{
    missingGraphTypes:ground.solutions.length, rawCores:second.cases.length,
    markedTypes:parents.length, markedLabelled:sharp.reduce((sum,c)=>sum+c.labelled_core_graphs,0),
    hittingNodes:ground.nodes, secondLinkNodes:second.nodes
  }, extensions:[]};
  for (const [total,target,previousBound,ordinaryBound] of [[11,99,72,75],[12,132,99,102],[13,172,132,136]]) {
    const unique=new Map(); let nodes=0, raw=0;
    for (const parent of parents) {
      verifyFamily(parent,previousBound);
      const result=extendMarkedTwins(parent,target,previousBound,ordinaryBound);
      nodes+=result.stats.nodes; raw+=result.found.length;
      for (const child of result.found) {
        verifyFamily(child,target);
        const {key,...labelled}=canonicalTwinParent(child);
        unique.set(key,labelled);
      }
    }
    parents=[...unique.values()];
    summary.extensions.push({total,target,nodes,raw,types:parents.length});
  }
  return summary;
}

function enumerateNear(codes) {
  const triples = [], tripleId = new Map(), fours = [];
  for (let a = 0; a < SIZE; a++)
    for (let b = 0; b < a; b++)
      for (let c = 0; c < b; c++) {
        tripleId.set(1 << a | 1 << b | 1 << c,triples.length);
        triples.push([a,b,c]);
      }
  for (let mask = 0; mask < 1 << SIZE; mask++) {
    if (popcount(mask) !== 4) continue;
    const faces = [];
    for (let v = 0; v < SIZE; v++)
      if ((mask >>> v) & 1) faces.push(tripleId.get(mask ^ (1 << v)));
    fours.push(faces);
  }
  let nodes = 0, packingPrunes = 0; const solutions = new Map(); let found = new Set(), eligible = [];
  function canHit(clauses,budget,chosen) {
    nodes++;
    if (budget < 0) return;
    if (clauses.length === 0) {
      function finish(at,extra,left) {
        if (!left) { found.add([...chosen,...extra].sort((a,b)=>a-b).join(",")); return; }
        for (let i=at; i<=eligible.length-left; i++) { const t=eligible[i];
          if (!chosen.includes(t)) finish(i+1,[...extra,t],left-1);
        }
      }
      finish(0,[],budget); return;
    }
    const frequency = Array(triples.length).fill(0);
    for (const row of clauses) for (const face of row) frequency[face]++;
    const weight = row => row.reduce((sum,t) => sum+frequency[t],0);
    const ordered = clauses.slice().sort((a,b) => weight(a)-weight(b));
    const used = new Set();
    let disjoint = 0;
    for (const row of ordered) {
      if (row.some(t => used.has(t))) continue;
      if (++disjoint > budget) {
        packingPrunes++;
        return false;
      }
      for (const face of row) used.add(face);
    }
    const branch = ordered[0].slice().sort((a,b) => frequency[b]-frequency[a]);
    for (const t of branch) canHit(clauses.filter(row => !row.includes(t)),budget-1,[...chosen,t]);
  }
  const records = [];
  for (const code of codes) {
    const graph = adjacency(SIZE,code);
    const m = popcount(code);
    const allowed = triples.map(([a,b,c]) =>
      Boolean((graph[a] & (1 << b | 1 << c)) || (graph[b] & (1 << c)))
    );
    const potential = allowed.filter(Boolean).length;
    const tetrahedra = fours.filter(row => row.every(t => allowed[t]));
    const before = nodes;
    eligible=allowed.flatMap((v,i)=>v?[i]:[]);found=new Set();canHit(tetrahedra,potential-(15+2*m),[]); if(found.size) {const assists=[...found].map(s=>{const rem=new Set(s.length?s.split(',').map(Number):[]);return triples.filter((t,i)=>allowed[i]&&!rem.has(i)).map(t=>t.reduce((p,v)=>p|1<<v,0)).sort((a,b)=>a-b);});solutions.set(code,assists);} records.push([code,m,potential,tetrahedra.length,nodes-before,found.size]);
  }
  return {nodes,packingPrunes,records,solutions:[...solutions]};
}

function classifyFixedLinkCores(records){
 function permutations(values){if(!values.length)return [[]];return values.flatMap((v,i)=>permutations(values.filter((_,j)=>j!==i)).map(rest=>[v,...rest]));}
 const permutations8=permutations([0,1,2,3,4,5,6,7]);const byGraph=new Map();for(const r of records){if(!byGraph.has(r.code))byGraph.set(r.code,[]);byGraph.get(r.code).push(r.core);}
 const types=[];
 for(const [code,cores] of byGraph){
   const pair=(a,b)=>a<b?b*(b-1)/2+a:a*(a-1)/2+b;
   const automorphisms=permutations8.filter(p=>{for(let j=1;j<8;j++)for(let i=0;i<j;i++)if(((code>>pair(i,j))&1)!==((code>>pair(p[i],p[j]))&1))return false;return true;});
   const keys=new Map(cores.map(c=>[c.join(","),c]));const seen=new Set();
   for(const core of cores){if(seen.has(core.join(",")))continue;const orbit=new Set();for(const p of automorphisms){const image=core.map(t=>{let m=0;for(let i=0;i<8;i++)if(t>>i&1)m|=1<<p[i];return m;}).sort((a,b)=>a-b).join(",");if(!keys.has(image))throw Error("missing isomorphic positive");orbit.add(image);seen.add(image);}
     types.push({code,core,graph_automorphisms:automorphisms.length,core_orbit:orbit.size,labelled_core_graphs:40320*orbit.size/automorphisms.length});
   }
 }return types;
}
function enumerateNearLevels(codes) {
  const near = enumerateNear(codes.filter(code => popcount(code) <= 10));
  const pairs = near.solutions.flatMap(([code,cores]) => cores.map(core => ({code,core})));
  const old71 = classifyFixedLinkCores(pairs);
  function toParent(x) {
    const missing = adjacency(8,x.code);
    return {n:8,core:x.core,link:missing.map((row,i) => (~row)&255&~(1<<i))};
  }
  const top = enumerateSharp(codes);
  const top72 = classifyTwinCores(enumerateSecondLinks(top.solutions).cases).map(toParent);
  function extendAll(parents,target,oldBound,unmarkedBound) {
    const all = new Map();
    let nodes = 0, raw = 0;
    for(const parent of parents) {
      const r = extendMarkedTwins(parent,target,oldBound,unmarkedBound);
      raw += r.found.length; nodes += r.stats.nodes;
      for(const child of r.found) {
        verifyFamily(child,target);
        const {key,...value} = canonicalTwinParent(child);
        all.set(key,value);
      }
    }
    return {parents:parents.length,nodes,raw,types:all.size,roster:[...all.values()]};
  }
  const top99=extendAll(top72,99,72,75), top132=extendAll(top99.roster,132,99,102);
  const near98=extendAll([...old71.map(toParent),...top72],98,72,75);
  const near131=extendAll([...near98.roster,...top99.roster],131,99,102);
  const final=extendAll([...near131.roster,...top132.roster],171,132,136);
  return {near71:{parents:codes.filter(g=>popcount(g)<=10).length,types:old71.length,
    rawCores:pairs.length,graphTypes:near.solutions.length,nodes:near.nodes},
    extensions:[near98,near131,final].map(({roster,...counts})=>counts)};
}
const fs=require("node:fs"),path=require("node:path");
const rows=fs.readFileSync(path.join(__dirname,"records.tsv"),"utf8").trim().split("\n");
const codes=rows.map(row=>Number(row.split("\t")[0]));
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"sharp-marked.json"),"utf8"));
if (process.argv.includes("--near")) {
  const actual=enumerateNearLevels(codes);
  if (JSON.stringify(actual)!==JSON.stringify(expected.near)) throw Error("Near-level replay mismatch");
  console.log(JSON.stringify(actual));
} else {
  const actual=replay(codes);
  if(JSON.stringify(actual)!==JSON.stringify(expected.replay))throw Error("Top-level replay mismatch");
  console.log(JSON.stringify(actual));
}
verifyFamily(expected.lower170,170);
