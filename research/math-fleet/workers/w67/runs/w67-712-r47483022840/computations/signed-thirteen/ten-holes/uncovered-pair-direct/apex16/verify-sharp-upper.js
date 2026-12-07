"use strict";
const SIZE = 8;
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

function enumerateNear(codes,target=71) {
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
    eligible=allowed.flatMap((v,i)=>v?[i]:[]);found=new Set();canHit(tetrahedra,potential-(target-56+2*m),[]); if(found.size) {const assists=[...found].map(s=>{const rem=new Set(s.length?s.split(',').map(Number):[]);return triples.filter((t,i)=>allowed[i]&&!rem.has(i)).map(t=>t.reduce((p,v)=>p|1<<v,0)).sort((a,b)=>a-b);});solutions.set(code,assists);} records.push([code,m,potential,tetrahedra.length,nodes-before,found.size]);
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

function noIndependentTriple(link){for(let i=0;i<link.length;i++)for(let j=0;j<i;j++)if(!(link[i]>>j&1))for(let k=0;k<j;k++)if(!(link[i]>>k&1)&&!(link[j]>>k&1))return false;return true;}

function seedApex(codes,target,allowed=noIndependentTriple){const good=codes.filter(g=>2*(28-popcount(g))+36>=target).filter(g=>allowed(adjacency(8,g).map((r,i)=>~r&255&~(1<<i))));const pos=enumerateNear(good,target);const entries=pos.solutions.flatMap(([code,cores])=>cores.map(core=>({code,core})));const types=classifyFixedLinkCores(entries).map(x=>({n:8,core:x.core,link:adjacency(8,x.code).map((row,i)=>(~row)&255&~(1<<i))}));return {codes:good.length,nodes:pos.nodes,raw:entries.length,types};}

function growApex(parents,target,oldCap,ordCap,allowed=noIndependentTriple){const types=new Map;let raw=0,nodes=0;for(const p of parents){const r=extendMarkedTwins(p,target,oldCap,ordCap);nodes+=r.stats.nodes;for(const f of r.found)if(allowed(f.link)){raw++;verifyFamily(f,target);const {key,...g}=canonicalTwinParent(f);types.set(key,g);}}return {parents:parents.length,nodes,raw,types:[...types.values()]};}
function activeLink(words,n,d){const t=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)t.push([i,j,k]);const hist={};let count=0,bad=[];for(const [id,w] of words.entries()){const links=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<t.length;i++)if(w[i]==="1"){const e=t[i];for(const x of e){const [y,z]=e.filter(v=>v!==x);links[x][y]|=1<<z;links[x][z]|=1<<y;}}for(let x=0;x<n;x++){const a=links[x];let deg=0;for(let j=0;j<n;j++)for(let i=0;i<j;i++)deg+=a[i]>>j&1;if(deg!==d)continue;count++;let ind=0;for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(i!==x&&j!==x&&!(a[i]>>j&1))for(let k=j+1;k<n;k++)if(k!==x&&!(a[i]>>k&1)&&!(a[j]>>k&1))ind++;hist[ind]=(hist[ind]||0)+1;if(ind===0)bad.push([id,x]);}}return {count,hist,bad};}
function findPairMin(words,n){
 const out=[],hist={},t=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)t.push([a,b,c]);
 for(const [id,w] of words.entries()){const cnt=Array.from({length:n},()=>Array(n).fill(0));let e=0;for(let i=0;i<t.length;i++)if(w[i]==="1"){const [a,b,c]=t[i];cnt[a][b]++;cnt[a][c]++;cnt[b][c]++;e++;}let min=n,pair=[];for(let b=1;b<n;b++)for(let a=0;a<b;a++){if(cnt[a][b]<min){min=cnt[a][b];pair=[a,b]}}hist[min]=(hist[min]||0)+1;out.push({id,e,min,pair});}return {hist,out};
}

function sharpUpper(codes,all12,words13,words335){
  const a72=seedApex(codes,72),a71=seedApex(codes,71);
  const b99=growApex(a72.types,99,72,75);
  const b98=growApex([...a71.types,...a72.types],98,72,75);
  const c131=growApex(b98.types,131,98,102);
  const r136=activeLink(all12.s12e136,12,34),r135=activeLink(all12.s12e135,12,35);
  const r174=activeLink(words13,13,42),r335=findPairMin(words335,16);
  if(b99.raw||c131.raw||r136.bad.length||r135.bad.length||r174.bad.length||
      r335.out.length!==958||r335.out.some(row=>row.e!==335||row.min!==5))
    throw Error("Extremal obstruction failed");
  const seed=x=>({cases:x.codes,nodes:x.nodes,labelled:x.raw,types:x.types.length});
  const extend=x=>({parents:x.parents,nodes:x.nodes,labelled:x.raw,types:x.types.length});
  const degree=x=>({vertices:x.count,independentTripleHistogram:x.hist,triangleFreeComplements:x.bad.length});
  return {condition:"The common link of the two twin vertices has independence number at most two.",
    ten72:seed(a72),ten71:seed(a71),eleven99:extend(b99),eleven98:extend(b98),twelve131:extend(c131),
    marked12at136:degree(r136),marked12at135:degree(r135),marked13at174:degree(r174),
    extremal16MinimumCodegrees:r335.hist,restrictedCaps:{11:98,12:130,13:169,14:215,15:269,16:331},
    unconditionalMarked16:{lower:330,upper:331}};
}
module.exports={seedApex,growApex,canonicalTwinParent,verifyFamily,activeLink,findPairMin};
if(require.main === module){
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib"),assert=require("node:assert/strict");
const wd=path.resolve(__dirname,"../../../..");
const codes=fs.readFileSync(path.resolve(__dirname,"../records.tsv"),"utf8").trim().split("\n").map(line=>Number(line.split("\t")[0]));
const all12=JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(wd,"signed-thirteen/ten-holes/parents/zip12.json.gz"))).toString("utf8"));
const words13=fs.readFileSync(path.join(wd,"sixteen/ordinary336-exclusion/ordinary174.txt"),"utf8").trim().split(/\s+/);
const packed=zlib.gunzipSync(fs.readFileSync(path.join(wd,"ordinary-seventeen/markstrom-335.gz")));
assert.equal(packed.length,958*70);
const words335=Array.from({length:958},(_,i)=>Array.from({length:560},(_,j)=>String((packed[70*i+(j>>3)]>>(j&7))&1)).join(""));
const actual=sharpUpper(codes,all12,words13,words335);
assert.deepEqual(actual,JSON.parse(fs.readFileSync(path.join(__dirname,"sharp-upper.json"),"utf8")));
console.log(JSON.stringify(actual));
}
