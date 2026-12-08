// Algebraic source: Alon Amit and Claude, seven-distances/data/L10.json at
// f60293a1805d5574a842e128c09d9d1d884dc78c. The input is the 228
// unlabelled distance patterns on ten planar points with at most six distances.
//
// This computation concerns coloured complete graphs. Each possible extension of P
// on n vertices has a facet Q formed by dropping its last old vertex. P and Q
// therefore have isomorphic common (n-1)-vertex faces, allowing global renaming
// of edge colours. Enumerate every such isomorphism (including permutations of
// absent colours), then every colour for the one missing edge. Test the other
// n-1 facets against the level below. This induction never needs coordinates.
// The input catalogue's geometric completeness is a separate proof obligation.
//
// Start at the seven-site catalogue to reconstruct all later levels without
// geometric calculations, or at the ten-site catalogue for the short run.
// Usage: node facet-closure.mjs path/to/L6.json-or-L7.json-or-L10.json [output.json] [5|6]
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";

function classify(basePatterns, maxSize = 14, palette = 6) {
  function matrix(word) {
    const n = (1 + Math.sqrt(1 + 8*word.length)) / 2;
    const m = Array.from({length:n}, () => Array(n).fill(-1));
    let e = 0;
    for (let i=0;i<n;i++) for (let j=i+1;j<n;j++) m[i][j] = m[j][i] = word[e++];
    return m;
  }
  function profile(m) {
    const n = m.length;
    const deg = Array.from({length:n}, () => Array(palette).fill(0));
    for (let i=0;i<n;i++) for (let j=i+1;j<n;j++) {
      const c=m[i][j]; deg[i][c]++; deg[j][c]++;
    }
    const sig=Array.from({length:palette},(_,c)=>deg.map(d=>d[c]).sort((a,b)=>a-b).join(','));
    return {m,deg,sig,key:[...sig].sort().join('|')};
  }
  function face(m,d) {
    const keep=Array.from({length:m.length},(_,i)=>i).filter(i=>i!==d);
    return {keep, ...profile(keep.map(i=>keep.map(j=>m[i][j])))};
  }
  function addToBucket(index,key,value) {
    if(!index.has(key)) index.set(key,[]); index.get(key).push(value);
  }
  function mappings(x,y,firstOnly,process) {
    if(x.key!==y.key) return false;
    const n=x.m.length; const cols=Array(palette).fill(-1); const assign=Array(n).fill(-1);
    const cands = x.sig.map(s=>y.sig.map((t,c)=>t===s?c:-1).filter(c=>c>=0));
    const colorOrder = cands.map((_,i)=>i).sort((i,j)=>cands[i].length-cands[j].length);
    function vertices() {
      const vc = x.deg.map(u=>y.deg.map((v,i)=>u.every((z,c)=>z===v[cols[c]])?i:-1).filter(i=>i>=0));
      if(vc.some(v=>!v.length)) return false;
      const order=vc.map((_,i)=>i).sort((i,j)=>vc[i].length-vc[j].length);
      function rec(r,used) {
        if(r===n) {process(cols,assign); return true;}
        const i=order[r]; let any=false;
        for(const j of vc[i]){
          if(used&(1<<j)) continue;
          let ok=true;
          for(let t=0;t<r;t++){const v=order[t]; if(cols[x.m[i][v]]!==y.m[j][assign[v]]){ok=false;break;}}
          if(!ok)continue;
          assign[i]=j;
          if(rec(r+1,used|(1<<j))){if(firstOnly)return true;any=true;}
        } return any;
      }
      return rec(0,0);
    }
    function colors(r,used) {
      if(r===palette) return vertices();
      const i=colorOrder[r]; let any=false;
      for(const j of cands[i]){
        if(used & (1<<j))continue; cols[i]=j;
        if(colors(r+1,used|(1<<j))){if(firstOnly)return true;any=true;}
      } return any;
    }
    return colors(0,0);
  }
  const same=(a,b)=>mappings(a,b,true,()=>{});
  let level=basePatterns.map(w=>profile(matrix(w))); const results=[];
  while(level.length && level[0].m.length<maxSize){
    const n=level[0].m.length;
    const all=new Map(), labelledFacets=new Map(), next=new Map(); let seen=0;
    for(const Q of level){
      addToBucket(all,Q.key,Q);
      Q.faces=Q.m.map((_,a)=>face(Q.m,a));
      for(let d=0;d<n;d++) addToBucket(labelledFacets,Q.faces[d].key,{Q,d,F:Q.faces[d]});
    }
    for(const P of level){
      const e=n-1, F=P.faces[e]; const words=new Set();
      for(const {Q,d,F:G} of labelledFacets.get(F.key)){
        mappings(G,F,false,(colors,vertices)=>{
          const row=Array(n).fill(-1);
          for(let q=0;q<n-1;q++) row[F.keep[vertices[q]]]=colors[Q.m[d][G.keep[q]]];
          for(let c=0;c<palette;c++){row[e]=c;words.add(row.join(''));}
        });
      }
      for(const str of words){
        const row=[...str].map(Number);
        const m=P.m.map((r,i)=>[...r,row[i]]);m.push([...row,-1]);
        let valid=true;
        for(let d=0;d<e;d++){
          const g=face(m,d);
          if(!(all.get(g.key)??[]).some(q=>same(g,q))){valid=false;break;}
        }
        if(!valid)continue;
        seen++; const g=profile(m);
        if(!(next.get(g.key)??[]).some(q=>same(g,q))) addToBucket(next,g.key,g);
      }
    }
    level=[...next.values()].flat();
    results.push({n:n+1,labelledExtensions:seen,patterns:level.map(q=>q.m.flatMap((r,i)=>r.slice(i+1)))});
  }
  return results;
}

const file = readFileSync(process.argv[2]);
const hash = createHash("sha1").update("blob " + file.length + "\0").update(file).digest("hex");
const sources = {
  "b334953fc79b7b63d61c4f04078ec7c3ea37b5f4": {n:12, count:15, levels:[3,0], fiveBase:1, fiveLevels:[0]},
  "f1f9493e2d76640b782bba91c7ecc6019d818ae4": {n:6, count:20229, fiveBase:1620, fiveLevels:[429,169,58,19,4,1,0]},
  "ab9db2a15ace697740f3dee3af1516301d498f41": {n:7, count:4667, levels:[1565,635,228,62,15,3,0], fiveBase:398, fiveLevels:[157,57,19,4,1,0]},
  "b49a49d183e5d6a8187af99674c472ea651765d8": {n:10, count:228, levels:[62,15,3,0], fiveBase:19, fiveLevels:[4,1,0]}
};
assert.ok(Object.hasOwn(sources, hash));
const expected = sources[hash];
const saved = JSON.parse(file);
const base = expected.n === 12 ? {n:12, count:15, patterns:saved.rows.filter(r=>r.order===12).map(r=>Array.from(r.word,Number))} : saved;
assert.equal(base.n, expected.n);
assert.equal(base.count, expected.count);
assert.equal(base.patterns.length, expected.count);
const palette = Number(process.argv[4] ?? 6);
assert.ok(palette === 5 || palette === 6);
assert.ok(palette === 5 || expected.levels, "the six-site replay is configured for the five-colour endpoint");
const input = base.patterns.filter(word => word.every(colour => colour < palette));
assert.equal(input.length, palette === 5 ? expected.fiveBase : expected.count);
const levels = classify(input, 14, palette);
const report = levels.map(({n,labelledExtensions,patterns}) => {
  const table = {};
  for (const row of patterns) {
    const spectrum = Array(palette).fill(0);
    for (const colour of row) spectrum[colour]++;
    const distances = spectrum.filter(x => x > 0).length;
    const rare = spectrum.filter(x => 0 < x && x <= n).length;
    const key = [distances,rare].join(",");
    table[key] = (table[key] || 0) + 1;
    if (n >= 11) assert.ok(rare >= 2);
  }
  return {n, survivors:patterns.length, labelledExtensions, histogramByDistancesAndRare:table};
});
assert.deepEqual(report.map(r => r.survivors), palette === 5 ? expected.fiveLevels : expected.levels);
console.log(JSON.stringify(report, null, 2));
if (process.argv[3]) writeFileSync(process.argv[3], JSON.stringify(levels) + "\n");
