'use strict';

// U has points 0..12, the fourteen holes are 13..26 (26 is infinity).
// Exterior directions are 27..65. Triple IDs are orbit*13 + position.
const indices = n => Array.from({length:n}, (_,i) => i);
const mod = x => (x%13+13)%13;
const shiftTriple = (t,j) => 13*Math.floor(t/13)+mod(t+j);
const pairs = a => a.flatMap((x,i) => a.slice(i+1).map(y => [x,y]));
const key = (x,y) => String(Math.min(x,y)) + ',' + Math.max(x,y);

function starters() {
  const result = [], chosen = [];
  function extend(used, differences) {
    if (used === 8191) {
      result.push(chosen.map(pair => pair.slice()));
      return;
    }
    let x=1;
    while (used & (1<<x)) x++;
    for (let y=x+1;y<13;y++) {
      const difference=Math.min(y-x,13+x-y);
      if ((used&(1<<y)) || (differences&(1<<difference))) continue;
      chosen.push([x,y]);
      extend(used|(1<<x)|(1<<y), differences|(1<<difference));
      chosen.pop();
    }
  }
  extend(1,0);
  return result;
}

function doubledSystem(starter) {
  const bases=[[0,1,4],[0,2,7]];
  const triples=[];
  for (const B of bases) for (let a=0;a<13;a++) triples.push(B.map(x=>mod(x+a)));
  for (let a=0;a<13;a++) triples.push([a,13+a,26]);
  for (const [x,y] of starter) for (let a=0;a<13;a++) {
    triples.push([a,13+mod(a+x),13+mod(a+y)]);
  }
  const seen=new Set();
  for (const T of triples) for (const [x,y] of pairs(T)) {
    const k=key(x,y);
    if (seen.has(k)) throw new Error('A doubled system repeats a point pair');
    seen.add(k);
  }
  if (triples.length!==117 || seen.size!==351) throw new Error('Incomplete STS(27)');
  return triples;
}

function classOrbits(triples,retainAll=false) {
  const masks=triples.map(T=>T.reduce((m,x)=>m|(1<<x),0));
  const seen=new Set(), kept=[], all=[];
  const reps=indices(13).map(a=>indices(7).map(j=>(2+j)*13+a));
  let totalClasses=0;
  for (let i=0;i<26;i++) for (let j=0;j<i;j++) {
    if (masks[i]&masks[j]) continue;
    const covered=masks[i]|masks[j], colors=indices(13).filter(x=>!(covered&(1<<x)));
    const selected=[i,j];
    function extend(at,used) {
      if (at<colors.length) {
        for (const id of reps[colors[at]]) {
          if (masks[id]&used) continue;
          selected.push(id);
          extend(at+1,used|masks[id]);
          selected.pop();
        }
        return;
      }
      if (used!==2**27-1) throw new Error('Parallel class misses a point');
      totalClasses++;
      const normalized=indices(13).map(s=>selected.map(t=>shiftTriple(t,s))
        .sort((a,b)=>a-b).join(',')).sort()[0];
      if (seen.has(normalized)) return;
      seen.add(normalized);
      const ids=normalized.split(',').map(Number);
      if (retainAll) all.push(ids);
      const shifted=indices(13).map(a=>ids.map(t=>shiftTriple(t,a)));
      const fixed=new Set(ids);
      if (shifted.slice(1).some(row=>row.filter(t=>fixed.has(t)).length>1)) return;
      const hist=Array(9).fill(0);
      for (const id of ids) hist[Math.floor(id/13)]++;
      if (hist.some(v=>v>3)) return;
      kept.push({ids,shifted,fixed,hist});
    }
    extend(0,covered);
  }
  if (totalClasses!==13*seen.size) throw new Error('Unexpected short parallel-class orbit');
  return {totalClasses,orbits:seen.size,kept,all};
}

function compatible(A,B) {
  return B.shifted.every(row=>row.filter(t=>A.fixed.has(t)).length<=1);
}

function classCovers(classes) {
  const result=[];
  for (let i=0;i<classes.length;i++) for (let j=0;j<i;j++) {
    const A=classes[i],B=classes[j];
    if (!compatible(A,B)) continue;
    const need=A.hist.map((v,t)=>3-v-B.hist[t]);
    if (need.some(v=>v<0)) continue;
    for (let k=0;k<j;k++) {
      const C=classes[k];
      if (C.hist.some((v,t)=>v!==need[t]) || !compatible(A,C) || !compatible(B,C)) continue;
      result.push([A,B,C].map(x=>x.ids));
    }
  }
  return result;
}

// Build all 117 six-blocks explicitly, recheck their point pairs, and derive
// the missing graph independently of the orbit test above.
function residualGraph(triples,bases) {
  const classes=bases.flatMap(B=>indices(13).map(s=>new Set(B.map(t=>shiftTriple(t,s)))));
  const blocks=triples.map((T,i)=>T.concat(indices(39).filter(y=>classes[y].has(i)).map(y=>27+y)));
  const used=new Set();
  for (const B of blocks) {
    if (B.length!==6 || new Set(B).size!==6) throw new Error('Invalid partial block');
    for (const [x,y] of pairs(B)) {
      const k=key(x,y);
      if (used.has(k)) throw new Error('Partial six-design repeats a pair');
      used.add(k);
    }
  }
  const miss=pairs(indices(66)).filter(([x,y])=>!used.has(key(x,y)));
  if (used.size!==1755 || miss.length!==390 || miss.some(([x,y])=>x<27 || y<27)) {
    throw new Error('Residual edge set differs from the partial design');
  }
  const edges=miss.map(([x,y])=>[x-27,y-27]);
  const ids=new Map(edges.map(([x,y],i)=>[key(x,y),i]));
  const neighbors=indices(39).map(x=>new Set(indices(39).filter(y=>ids.has(key(x,y)))));
  if (neighbors.some(a=>a.size!==20)) throw new Error('Residual graph is not 20-regular');
  return {edges,ids,neighbors};
}

// In the compatibility graph, adjacent six-cliques share no edge.
// A proper coloring bounds the size of a mutually compatible family.
function maximumPacking(cliques) {
  const neighbors=cliques.map((c,i)=>new Set(indices(cliques.length).filter(j=>
    j!==i && cliques[j].filter(x=>c.includes(x)).length<=1)));
  let best=[], nodes=0;
  const stack=[];
  function expand(candidates) {
    nodes++;
    const order=[], bounds=[];
    let remaining=candidates.slice(), color=0;
    while (remaining.length) {
      color++;
      const independent=[], next=[];
      for (const v of remaining) {
        if (independent.every(x=>!neighbors[v].has(x))) {
          independent.push(v);
          order.push(v);
          bounds.push(color);
        } else next.push(v);
      }
      remaining=next;
    }
    for (let i=order.length-1;i>=0;i--) {
      if (stack.length+bounds[i]<=best.length) return;
      const v=order[i];
      stack.push(v);
      if (stack.length>best.length) best=stack.slice();
      const next=order.slice(0,i).filter(x=>neighbors[v].has(x));
      if (next.length) expand(next);
      stack.pop();
    }
  }
  expand(indices(cliques.length).sort((a,b)=>neighbors[b].size-neighbors[a].size));
  if (pairs(best).some(([a,b])=>!neighbors[a].has(b))) throw new Error('Invalid packing witness');
  return {size:best.length,searchNodes:nodes,witness:best.map(i=>cliques[i])};
}

function fractionalHardCase(graph,cliques) {
  const shift=(v,j)=>13*Math.floor(v/13)+(v%13+j)%13;
  const scarce=new Set();
  for (const [u,v] of [[0,6],[0,14],[0,18]]) for (const j of indices(13)) {
    scarce.add(key(shift(u,j),shift(v,j)));
  }
  if (scarce.size!==39 || cliques.some(c=>pairs(c).filter(([x,y])=>scarce.has(key(x,y))).length<2)) {
    throw new Error('Scarce-edge upper certificate failed');
  }
  const numerators=[
    [[0,4,15,18,29,37],1], [[0,4,18,20,36,37],1], [[0,6,15,18,36,37],1],
    [[0,6,20,22,31,36],2], [[0,6,22,24,30,38],1]
  ];
  const load=graph.edges.map(()=>0), known=new Set(cliques.map(c=>c.join(',')));
  let total=0;
  for (const [c,weight] of numerators) for (const j of indices(13)) {
    const image=c.map(x=>shift(x,j)).sort((a,b)=>a-b);
    if (!known.has(image.join(','))) throw new Error('Fractional packing uses a nonclique');
    for (const [x,y] of pairs(image)) load[graph.ids.get(key(x,y))]+=weight;
    total+=weight;
  }
  if (total!==78 || Math.max(...load)>4) throw new Error('Fractional packing loads failed');
  return {scarceEdgeOrbits:[[0,6],[0,14],[0,18]],scarceEdges:39,
    fractionalPackingQuarterUnits:total,fractionalOptimum:'39/2'};
}

function finish(graph) {
  const cliques=[], selected=[];
  function extend(candidates) {
    if (selected.length===6) {
      cliques.push(selected.slice());
      return;
    }
    for (let i=0;i<=candidates.length-(6-selected.length);i++) {
      const x=candidates[i];
      selected.push(x);
      extend(candidates.slice(i+1).filter(y=>graph.neighbors[x].has(y)));
      selected.pop();
    }
  }
  extend(indices(39));
  const byClique=cliques.map(C=>pairs(C).map(([x,y])=>graph.ids.get(key(x,y))));
  const byEdge=graph.edges.map(()=>[]);
  byClique.forEach((E,i)=>E.forEach(e=>byEdge[e].push(i)));
  const minimumChoices=Math.min(...byEdge.map(v=>v.length));
  const used=new Uint8Array(graph.edges.length);
  let searchNodes=0;
  function exact(depth) {
    searchNodes++;
    if (depth===26) return true;
    let best=null;
    for (let e=0;e<used.length;e++) {
      if (used[e]) continue;
      const opts=byEdge[e].filter(i=>byClique[i].every(k=>!used[k]));
      if (!opts.length) return false;
      if (!best || opts.length<best.length) best=opts;
    }
    for (const c of best) {
      byClique[c].forEach(e=>used[e]=1);
      if (exact(depth+1)) return true;
      byClique[c].forEach(e=>used[e]=0);
    }
    return false;
  }
  const completes=minimumChoices>0 && exact(0);
  const first=byEdge.findIndex(row=>row.length===minimumChoices);
  const certificate={edge:graph.edges[first],branches:[]};
  if (minimumChoices>0 && !completes) {
    for (const c of byEdge[first]) {
      const occupied=new Set(byClique[c]);
      const obstruction=byEdge.findIndex((row,e)=>!occupied.has(e) &&
        row.every(k=>byClique[k].some(v=>occupied.has(v))));
      if (obstruction<0) throw new Error('The first-level obstruction was insufficient');
      certificate.branches.push({clique:cliques[c],blockedEdge:graph.edges[obstruction],
        blockedEdgeOriginalChoices:byEdge[obstruction].length});
    }
  }
  return {sixCliques:cliques.length,minimumChoices,searchNodes,completes,certificate,
    packing:maximumPacking(cliques),
    fractional:cliques.length===130?fractionalHardCase(graph,cliques):null};
}

// A fractional, nonsymmetric-selection relaxation on the patterned doubling.
// The Gram matrix is scaled by the common weight denominator throughout.
function fractionalClassCertificate(all) {
  const denominator=26328n;
  const H=indices(117).map(()=>new BigInt64Array(117));
  let minWeight=Infinity,maxWeight=0;
  for (const ids of all) {
    const n=Array(9).fill(0);
    for (const id of ids) n[Math.floor(id/13)]++;
    const w=379*n[0]+381*n[1]-16*(n[3]+n[5]+n[6]);
    minWeight=Math.min(minWeight,w);
    maxWeight=Math.max(maxWeight,w);
    for (const j of indices(13)) {
      const translated=ids.map(k=>shiftTriple(k,j));
      for (const a of translated) for (const b of translated) H[a][b]+=BigInt(w);
    }
  }
  let maxPair=0n;
  for (let i=0;i<117;i++) {
    if (H[i][i]!==3n*denominator ||
        H[i].reduce((v,x)=>v+x,0n)!==27n*denominator) throw new Error('Fractional class margin failed');
    for (let j=0;j<117;j++) {
      if (i!==j && H[i][j]>maxPair) maxPair=H[i][j];
    }
  }
  if (minWeight<=0 || maxPair>denominator) throw new Error('Fractional class weight or pair cap failed');
  for (let i=0;i<117;i++) for (let j=0;j<117;j++) H[i][j]=117n*H[i][j]-27n*denominator;
  let norm=0n;
  for (let i=0;i<117;i++) {
    let absoluteRow=0n;
    for (let j=0;j<117;j++) {
      let value=0n;
      for (let k=0;k<117;k++) value+=H[i][k]*H[k][j];
      absoluteRow+=value<0n?-value:value;
    }
    if (absoluteRow>norm) norm=absoluteRow;
  }
  const limit=144n*(117n*denominator)**2n;
  if (norm>=limit) throw new Error('Fractional spectral bound failed');
  return {denominator:denominator.toString(),minimumClassNumerator:minWeight,
    maximumClassNumerator:maxWeight,maximumPairNumerator:maxPair.toString(),
    scaledSquaredRowNorm:norm.toString(),scaledSquaredCeiling:limit.toString()};
}

const all=starters(),survivors=[];
let patternedFractional;
let totalClassOrbits=0,partialEnumerations=0;
for (const [i,starter] of all.entries()) {
  const patterned=starter.every(([x,y])=>mod(x+y)===0);
  const system=doubledSystem(starter), c=classOrbits(system,patterned);
  if (patterned) patternedFractional=fractionalClassCertificate(c.all);
  totalClassOrbits+=c.orbits;
  partialEnumerations+=c.totalClasses;
  for (const bases of classCovers(c.kept)) {
    const residual=finish(residualGraph(system,bases));
    survivors.push({starterIndex:i,starter,bases,residual});
  }
}
if (all.length!==133 || survivors.length!==3 || survivors.some(x=>x.residual.completes)) {
  throw new Error('Cyclic partial class cover census changed');
}
if (String(survivors.map(x=>x.residual.packing.size).sort((a,b)=>a-b))!=='0,13,17') {
  throw new Error('Residual packing maximum changed');
}
console.log(JSON.stringify({starters:all.length,totalClassOrbits,partialEnumerations,
  labelledStartersWithCovers:new Set(survivors.map(x=>x.starterIndex)).size,survivors,patternedFractional},null,2));
