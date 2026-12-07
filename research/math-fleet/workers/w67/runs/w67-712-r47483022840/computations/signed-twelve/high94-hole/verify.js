"use strict";
/*
# Exact eleven-point one-hole bound

Every admissible eleven-point template with one hole has at most 93 ordinary triples. The preceding cap was 94. A hypothetical size-94 template has ordinary degrees at least 27 at the three hole vertices and at least 25 at the eight others by the ten-point caps 67 (no holes) and 69 (one hole). Their baseline sum is 281 and the true degree sum is 282. When the surplus lies outside the hole, the earlier marked94-hole packet excludes it. Here the hole is {a,b,c} with degrees 28,27,27 in that order and all eight outsiders have degree 25.

Delete either b or c. Each resulting E67/H0 ten-point graph has degrees 20 nine times and 21 once by the E48-to-E67 exclusion. Thus at b and c the nonnegative deficits, defined by δ_uv = degree(v)−20−c_uv, have sum 1. In particular c_bc=7−δ_bc, c_ab=8−δ_ba and c_ac=8−δ_ca. We denote the latter deficits by δ_ab and δ_ac respectively. The unique hole abc contributes no ordinary edge. Inclusion–exclusion gives 35−δ_bc−δ_ab−δ_ac ordinary edges on the eight outsiders. The eight-point cap is 34. Up to swapping b,c the exhaustive possibilities for (δ_bc,δ_ab,δ_ac) are (1,0,0), (0,1,0), (0,1,1).

Restore a to the eight-point base. The nine-point child has 47−δ_bc edges. At each old vertex j its degree is 16+δ_bj+δ_cj−1[{b,c,j} nonordinary]. Exactly 1+δ_bc of these eight triples are nonordinary. The deficits δ_bj and δ_cj form unit vectors or zero according to the remaining deficit budgets at b and c. The primary search generates all these labelled degree sequences. A separate search tests their sorted forms directly.

The three possible edge-count transitions and outside degree sequences are

| Eight to nine | Sorted ordinary degrees on the eight outsiders |
| --- | --- |
| 34 to 46 | 15 twice and 16 six times |
| 34 to 47 | 16 eight times, or one 15, six 16s and one 17 |
| 33 to 47 | one 15 and seven 16s |

Every parent and child is hole-free. The established roster consists of four E34 and 195 E33 ordinary parent isomorphism types. All parent orientations, including singleton and empty rows, and all 3^8 incoming/outgoing/blank attachments are searched. Both implementations find 457 parent orientations and 2,998,377 attachments. Exactly 185,880 have the requested edge count and 7,714 of those are tetrahedron-free. None has a required degree sequence. All 199 per-parent comparisons agree.

Combining this exclusion with the separate low-hole bound for the outside-surplus case proves E11(H=1)≤93. An exact Lean combinatorial proof remains pending. The upper bound E11(H=0)≤92 and E11(H=2,3)≤95,96 remain available from the previous low-endpoint packet. At E127/H3 on twelve vertices these caps force signed degree at least 31 at each vertex, with exact equality by the sum. A vertex on three holes would leave E93/H0 and a vertex on two would leave E94/H1. The remaining three-disjoint-hole case is excluded by the complete normalized twelve-row census. Hence E12(H=3)≤126. For a single twelve-point hole, summing over deletions gives 9E≤3·92+9·93=1113 and therefore E≤123.

*/
const assert = require("node:assert/strict");
const parents = require("../marked94-hole/parents.json");
const primary = (()=>{

function countBits(mask) {
  let count=0;
  for (;mask;mask&=mask-1) count++;
  return count;
}
function pairsOf(n) {
  const pairs=[];
  for(let mask=0;mask<(1<<n);mask++) if(countBits(mask)===2) pairs.push(mask);
  return pairs;
}
function allHoleFreeRows(n,ordinary) {
  const full=(1<<n)-1;
  const target=n*(n-1)*(n-2)/6-ordinary.length;
  const domains=Array.from({length:n},(_,vertex)=>{
    const conflicts=ordinary.filter(t=>t&(1<<vertex)).map(t=>t^(1<<vertex));
    const result=[];
    for(let mask=0;mask<=full;mask++) {
      if((mask&(1<<vertex))||conflicts.some(p=>(p&mask)===p)) continue;
      const degree=countBits(mask);
      result.push({mask,forks:degree*(degree-1)/2});
    }
    return result;
  });
  const row=Array(n).fill(0),assignments=[];
  let nodes=0;
  function visit(assigned,forks) {
    nodes++;
    if(forks>target) return;
    if(assigned===full) {if(forks===target)assignments.push(row.slice());return;}
    let vertex=-1,choices=null,upper=forks;
    for(let i=0;i<n;i++) {
      if(assigned&(1<<i))continue;
      let blocked=0;
      for(let j=0;j<n;j++)if((assigned&(1<<j))&&(row[j]&(1<<i)))blocked|=1<<j;
      const remaining=domains[i].filter(choice=>!(choice.mask&blocked));
      upper+=Math.max(...remaining.map(choice=>choice.forks));
      if(choices===null||remaining.length<choices.length){vertex=i;choices=remaining;}
    }
    if(upper<target)return;
    for(const choice of choices){row[vertex]=choice.mask;visit(assigned|(1<<vertex),forks+choice.forks);}
    row[vertex]=0;
  }
  visit(0,0);
  return {nodes,assignments};
}
function ordinaryDegrees(n,ordinary) {
  return Array.from({length:n},(_,i)=>ordinary.filter(t=>t&(1<<i)).length);
}

function casesForHighHole() {
  const cases=[];
  for (const [bc,ab,ac] of [[1,0,0],[0,1,0],[0,1,1]]) {
    const size8=35-bc-ab-ac, size9=47-bc, candidates=new Map();
    const outside=Array.from({length:8},(_,i)=>i);
    const signB=(1-bc-ab) ? outside : [-1];
    const signC=(1-bc-ac) ? outside : [-1];
    for (const b of signB) for (const c of signC) {
      for (let missing=0;missing<256;missing++) {
        if (countBits(missing)!==1+bc) continue;
        const degrees=outside.map(j=>16+Number(b===j)+Number(c===j)-((missing>>j)&1));
        const key=degrees.join(",");
        const marked=bc?9:ac?8:c;
        if (marked<0) throw Error("Missing surplus of c deletion");
        candidates.set(key,(candidates.get(key)||0)|(1<<marked));
      }
    }
    cases.push({bc,ab,ac,size8,size9,candidates});
  }
  return cases;
}
function firstRestoration(ordinary,parentIndex,cases) {
  const n=8,full=255,pairs=pairsOf(n),allPairs=(1<<28)-1;
  const degrees=ordinaryDegrees(n,ordinary),inside=new Int32Array(256);
  for(let mask=0;mask<256;mask++)for(let i=0;i<28;i++)if((pairs[i]&mask)===pairs[i])inside[mask]|=1<<i;
  const touching=Array.from({length:n},(_,v)=>allPairs^inside[full^(1<<v)]);
  const triangles=ordinary.map(t=>inside[t]);
  const base=allHoleFreeRows(n,ordinary);
  const stats={orientations:base.assignments.length,nodes:base.nodes,attachments:0,edgeCompatible:0,k4Free:0,marked:0};
  const children=[];
  const choices=cases.filter(c=>c.size8===ordinary.length);
  for(const rows of base.assignments) {
    const blocked=new Int32Array(256);
    for(let mask=1;mask<256;mask++) {
      const bit=mask&-mask,u=31-Math.clz32(bit);
      blocked[mask]=blocked[mask^bit]|(inside[rows[u]|bit]&touching[u]);
    }
    for(let incoming=0;incoming<=255;incoming++){
      const avail=255^incoming;
      for(let out=avail;;out=(out-1)&avail){
        stats.attachments++;
        const link=allPairs&~(blocked[incoming]|inside[out]);
        const size=ordinary.length+countBits(link),applicable=choices.filter(c=>c.size9===size);
        if(applicable.length){
          stats.edgeCompatible++;
          if(triangles.every(t=>(link&t)!==t)){
            stats.k4Free++;
            const nextDegrees=degrees.map((d,v)=>d+countBits(link&touching[v]));
            const key=nextDegrees.join(",");
            for(const c of applicable) {
              const marks=c.candidates.get(key);
              if(!marks)continue;
              stats.marked++;
              children.push({parentIndex,bc:c.bc,ab:c.ab,ac:c.ac,size9:size,
                rows:rows.map((r,i)=>r|(((incoming>>i)&1)<<8)).concat(out),
                ordinary:ordinary.concat(pairs.flatMap((p,i)=>(link&(1<<i))?[p|256]:[])),
                degrees:nextDegrees.concat(size-ordinary.length),marks});
            }
          }
        }
        if(out===0)break;
      }
    }
  }
  return {stats,children};
}
return {casesForHighHole,firstRestoration};

})();
const independent = (()=>{

function independentHighHole(ordinary,parentIndex) {
  function bitCount(mask){let result=0;for(;mask;mask&=mask-1)result++;return result;}
  const n=8,full=255,missing=56-ordinary.length;
  const pairs=[],triples=[];
  for(let mask=0;mask<=full;mask++){
    if(bitCount(mask)===2)pairs.push(mask);
    if(bitCount(mask)===3)triples.push(mask);
  }
  const parentSet=new Set(ordinary),rows=[];
  const degrees=Array.from({length:n},(_,i)=>ordinary.filter(t=>t&(1<<i)).length);
  const domains=Array.from({length:n},(_,vertex)=>{
    const conflict=ordinary.filter(t=>t&(1<<vertex)).map(t=>t^(1<<vertex));
    const list=[];
    for(let mask=0;mask<=full;mask++){
      if((mask&(1<<vertex))||conflict.some(pair=>(pair&mask)===pair))continue;
      const degree=bitCount(mask);list.push({mask,degree,forks:degree*(degree-1)/2});
    }
    return list;
  });

  const stats={rowNodes:0,orientations:0,attachments:0,edgeCompatible:0,k4Free:0,marked:0};
  // Sorted outside degrees across both low-hole deletions. The two unit
  // corrections in the 34-to-47 case either coincide or have opposite signs.
  function allowedOutside(size9, degrees) {
    const signature=degrees.slice().sort((a,b)=>a-b).join(",");
    if(ordinary.length===34 && size9===46)return signature==="15,15,16,16,16,16,16,16";
    if(ordinary.length===34 && size9===47)return signature==="16,16,16,16,16,16,16,16" ||
      signature==="15,16,16,16,16,16,16,17";
    if(ordinary.length===33 && size9===47)return signature==="15,16,16,16,16,16,16,16";
    return false;
  }
  function attach() {
    stats.orientations++;
    for(const triple of triples){
      let forks=0;
      for(let bits=triple;bits;bits&=bits-1){
        const bit=bits&-bits,vertex=31-Math.clz32(bit),other=triple^bit;
        if((rows[vertex]&other)===other)forks++;
      }
      if(forks>1||parentSet.has(triple)===Boolean(forks))throw Error("parent partition");
    }
    for(let outgoing=0;outgoing<=full;outgoing++){
      const remaining=full^outgoing;
      for(let incoming=remaining;;incoming=(incoming-1)&remaining){
        stats.attachments++;
        let forks=bitCount(outgoing)*(bitCount(outgoing)-1)/2;
        for(let i=0;i<n;i++)if(incoming&(1<<i))forks+=bitCount(rows[i]);
        const size9=ordinary.length+28-forks;
        if(size9===47 || (ordinary.length===34 && size9===46)){
          stats.edgeCompatible++;
          const link=[];
          for(const pair of pairs){
            const low=pair&-pair,i=31-Math.clz32(low),j=31-Math.clz32(pair^low);
            const outFork=(outgoing&pair)===pair;
            const oldFork=((incoming&(1<<i))&&(rows[i]&(1<<j)))||((incoming&(1<<j))&&(rows[j]&(1<<i)));
            if(!outFork&&!oldFork)link.push(pair);
          }
          if(link.length+ordinary.length!==size9)throw Error("first link size");
          const linkSet=new Set(link);
          const tetrahedron=ordinary.some(triple=>{
            let count=0;for(let bits=triple;bits;bits&=bits-1)if(linkSet.has(triple^(bits&-bits)))count++;
            return count===3;
          });
          if(!tetrahedron){
            stats.k4Free++;
            const linkDegree=Array.from({length:n},(_,i)=>link.filter(pair=>pair&(1<<i)).length);
            const newDegree=linkDegree.map((d,i)=>d+degrees[i]);
            if(allowedOutside(size9,newDegree))stats.marked++;
          }
        }
        if(incoming===0)break;
      }
    }
  }
  function visit(vertex,forks){
    stats.rowNodes++;
    if(vertex===n){if(forks===missing)attach();return;}
    let upper=forks,own=null;
    for(let i=vertex;i<n;i++){
      let blocked=0;for(let j=0;j<vertex;j++)if(rows[j]&(1<<i))blocked|=1<<j;
      const available=domains[i].filter(row=>!(row.mask&blocked));
      upper+=Math.max(...available.map(row=>row.forks));
      if(i===vertex)own=available;
    }
    if(upper<missing)return;
    for(const row of own){rows[vertex]=row.mask;visit(vertex+1,forks+row.forks);}
  }
  visit(0,0);
  return stats;
}

return {independentHighHole};

})();
const cases=primary.casesForHighHole();
const totals={orientations:0,attachments:0,edgeCompatible:0,k4Free:0,marked:0};
assert.equal(parents.length,199);
for (const [i,parent] of parents.entries()) {
  const a=primary.firstRestoration(parent,i,cases), b=independent.independentHighHole(parent,i);
  for(const key of Object.keys(totals)){
    assert.equal(a.stats[key],b[key], `Parent ${i} on ${key}`);
    totals[key]+=b[key];
  }
  assert.equal(a.children.length,0);
}
assert.deepEqual(totals,{orientations:457,attachments:2998377,edgeCompatible:185880,k4Free:7714,marked:0});
console.log(JSON.stringify(totals,null,2));
