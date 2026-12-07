#!/usr/bin/env node
// Finite arithmetic certificate for two arbitrary off-plane Klein-four orbits.
// Coordinates of symbolic matrices are coefficient arrays over the integers.
import assert from 'node:assert/strict';

const range = count => Array.from({length:count},(_,i)=>i);
const gcd = (a,b) => b ? gcd(b,a%b) : Math.abs(a);
const add = (v,w,s=1) => v.map((x,i)=>x+s*w[i]);
const neg = v => v.map(x=>-x);
const norm = v => {
  const g=v.reduce(gcd,0)*Math.sign(v.find(x=>x)||1);
  return v.map(x=>x/(g||1));
};

const rows4=range(4).map(i=>range(4).map(j=>Number(i===j)));

function marks([a,b,c,d]) {
  return [[a,add(b,a),c,add(d,c)], [a,add(b,a,-1),c,add(d,c,-1)],
          [b,neg(a),d,neg(c)], [add(a,c),add(b,d),c,d],
          [add(a,c,-1),add(b,d,-1),c,d], [neg(c),neg(d),a,b]];
}
function sym([a,b,c,d]) {
  return [[a,b,c,d],[a,neg(b),neg(c),d],[d,neg(b),neg(c),a],[d,b,c,a]];
}
function forms([a,b,c,d]) {
  return [add(a,d),add(a,d,-1),add(b,c),add(b,c,-1),
          ...[-1,1].flatMap(i=>[-1,1].map(j=>add(add(a,d,i),c,j)))];
}
function hermite(rows) {
  const m = rows.filter(r => r.some(x => x)).map(r => r.slice());
  let rank = 0;
  for (let col = 0; col < 4; col++) {
    const first = m.findIndex((r,i) => i >= rank && r[col]);
    if (first < 0) continue;
    [m[rank],m[first]] = [m[first],m[rank]];
    for (let j = rank + 1; j < m.length; j++) {
      while (m[j][col]) {
        const q = Math.trunc(m[rank][col] / m[j][col]);
        const previous = m[rank];
        m[rank] = m[j];
        m[j] = add(previous,m[j],-q);
      }
    }
    if (m[rank][col] < 0) m[rank] = neg(m[rank]);
    for (let j = 0; j < rank; j++) {
      const q = Math.floor(m[j][col] / m[rank][col]);
      m[j] = add(m[j],m[rank],-q);
    }
    rank++;
  }
  return m.slice(0,rank);
}

// For odd moduli an even row can be halved without changing its zero set.
// Find dependencies mod 2 by trying all subsets of at most four basis rows.
function oddHermite(rows) {
  let h = hermite(rows);
  for (;;) {
    let half;
    for (let mask = 1; mask < (1 << h.length); mask++) {
      let sum = [0,0,0,0];
      h.forEach((v,i) => { if ((mask >> i) & 1) sum = add(sum,v); });
      if (sum.every(x => x % 2 === 0)) {
        half = sum.map(x => x / 2);
        break;
      }
    }
    if (!half) return h;
    h = hermite([...h,half]);
  }
}
function rowBelongs(h, row) {
  let rest = row.slice();
  for (const v of h) {
    const i = v.findIndex(x => x);
    if (rest[i] % v[i]) return false;
    rest = add(rest,v,-rest[i]/v[i]);
  }
  return rest.every(x => x === 0);
}
function subsets(a,k) {
  if (!k) return [[]];
  return a.flatMap((v,i) => subsets(a.slice(i+1),k-1).map(t => [v,...t]));
}
function determinant(a) {
  if (a.length === 1) return a[0][0];
  return a[0].reduce((s,x,j) => s + (j % 2 ? -x : x) *
    determinant(a.slice(1).map(r => r.filter((_,c) => c !== j))), 0);
}
function index(h) {
  if (!h.length) return 1;
  const minors = subsets([0,1,2,3],h.length);
  return minors.reduce((g,J) => gcd(g,determinant(h.map(v => J.map(j => v[j])))),0);
}
function primitive(v) {
  const factor = v.reduce(gcd,0) * Math.sign(v.find(x => x) || 1);
  return v.map(x => x / (factor || 1));
}
function nullBasis(h) {
  const pivots = h.map(v => v.findIndex(x => x));
  return [0,1,2,3].filter(j => !pivots.includes(j)).map(free => {
    let v = [0,0,0,0];
    v[free] = 1;
    for (let i = h.length - 1; i >= 0; i--) {
      const rhs = -h[i].reduce((s,x,j) => s + x*v[j],0);
      v = v.map(x => x*h[i][pivots[i]]);
      v[pivots[i]] = rhs;
      v = primitive(v);
    }
    return v;
  });
}
const det2 = ([a,b,c,d]) => a*d-b*c;
function singularSpace(h) {
  const b = nullBasis(h);
  return b.every((v,i) => det2(v) === 0 &&
    b.slice(i+1).every(w => det2(add(v,w)) === 0));
}

function quotientBall(seed,distance,G) {
  const all=new Map([[G.orbit(seed),seed]]);
  let frontier=[seed];
  for(let i=0;i<distance;i++) {
    const next=[];
    for(const x of frontier)for(const y of G.neighbors(x)){
      const k=G.orbit(y);
      if(!all.has(k)){all.set(k,y);next.push(y);}
    }
    frontier=next;
  }
  return all;
}
function protectedMatching(seed,other,G,below,save=false,active=[true,true]) {
  const upper=new Set([...sym(seed),...sym(other)].map(G.key));
  const sources=new Map([...(active[0]?sym(seed):[]),...(active[1]?sym(other):[])]
    .map(w=>[G.key(w),w]));
  const available=y=>(!G.plane(y)||below(y))&&!upper.has(G.key(y));
  const competing=q=>G.plane(q)&&!below(q);
  let answer;
  for(let depth=0;depth<=2;depth++) {
    const Q=new Map(),Y=new Map();
    const enclose=y=>{
      for(const q of G.neighbors(y)) if(competing(q)) Q.set(G.key(q),q);
    };
    for(const x of sources.values())for(const y of G.neighbors(x))
      if(available(y))Y.set(G.key(y),y);
    for(const y of Y.values())enclose(y);
    for(let j=0;j<=depth;j++) {
      for(const q of [...Q.values()])for(const y of G.neighbors(q)) {
        if(!available(y))continue;
        if(j===depth && !G.neighbors(y).filter(competing).every(z=>Q.has(G.key(z))))continue;
        Y.set(G.key(y),y);
        enclose(y);
      }
    }
    const all=new Map([...sources,...Q]),matching=new Map();
    function augment(x,seen) {
      for(const y of G.neighbors(x)) {
        const k=G.key(y);
        if(!Y.has(k)||seen.has(k))continue;
        seen.add(k);
        const old=matching.get(k);
        if(old===undefined||augment(all.get(old),seen)) {
          matching.set(k,G.key(x));
          return true;
        }
      }
      return false;
    }
    for(const x of all.values())augment(x,new Set());
    assert.equal(new Set(matching.values()).size,matching.size);
    for(const [y,x] of matching)assert(G.neighbors(all.get(x)).some(w=>G.key(w)===y));
    for(const y of Y.values())assert(available(y)&&G.neighbors(y).filter(competing).every(q=>Q.has(G.key(q))));
    answer={other:G.key(other),depth,sourceOrbitPoints:sources.size,
            competitors:Q.size,destinations:Y.size,deficit:all.size-matching.size};
    if(save)answer.vertices=[...sources.values(),...Q.values(),...Y.values(),...[...Y.values()].flatMap(G.neighbors)];
    if(!answer.deficit)break;
  }
  return answer;
}
function representative(m) {
  // Left D preserves all six marked relations and the union of the two planes.
  const all=sym(scalarCoordinates(m)).flatMap(v=>{
    const w=v.map(a=>a[0]);
    return [w,w.map((a,i)=>i<2?a:-a)];
  }).map(norm);
  all.sort((u,v)=>u.join(',').localeCompare(v.join(',')));
  return all[0];
}


const scalarCoordinates=m=>m.map(x=>[x]);
const hnf=oddHermite, contained=rowBelongs, idx=index, basis=nullBasis, detIdent=singularSpace, choose=subsets;
function remainder(H,v) {
  let out=v.slice();
  for(const row of H) {
    const i=row.findIndex(x=>x);
    const d=Math.floor(out[i]/row[i]);
    if(d)out=out.map((x,j)=>x-d*row[j]);
  }
  return out;
}
let maxEntry = 0, maxTest = 0;
function orbitAlgebra(H) {
  const bnd=H.length===3?basis(H)[0].map(a=>idx(H)*a):[0,0,0,0];
  const abs=v=>Math.abs(v.reduce((s,x,i)=>s+x*bnd[i],0));
  const rc=new Map();
  const rem=v=>{const k=v.join(',');if(!rc.has(k))rc.set(k,remainder(H,v));return rc.get(k)};
  const normalize=m=>{for(const v of m)maxEntry=Math.max(maxEntry,abs(v));return m.map(rem)};
  const zero=v=>{maxTest=Math.max(maxTest,abs(v));return rem(v).every(x=>!x)};
  const code=m=>normalize(m).flat().join(',');
  const key=m=>[code(m),code(m.map(neg))].sort()[0];
  const orbit=m=>sym(m).map(key).sort()[0];
  const plane=m=>forms(m).slice(0,2).some(zero);
  const dirty=m=>forms(m).some(zero);
  const neighbors=m=>marks(m).map(normalize);
  const targets=m=>new Set(neighbors(m).filter(y=>!dirty(y)&&orbit(y)!==orbit(m)).map(orbit));
  return {normalize,zero,key,orbit,plane,dirty,neighbors,targets};
}
function canonicalLattice(H) {
  const v=[];
  for(const swap of [false,true])for(const reflect of [false,true])for(const bottom of [false,true]) {
    const rows=H.map(u=>{
      let [a,b,c,d]=u;
      if(bottom){c=-c;d=-d}
      if(reflect){b=-b;c=-c}
      if(swap){[a,d]=[d,a]}
      return [a,b,c,d]
    });
    v.push(JSON.stringify(hnf(rows)));
  }
  v.sort();
  return v[0];
}
function auditLattice(H) {
  const G=orbitAlgebra(H), seed=G.normalize(rows4), k=G.orbit(seed);
  if(G.plane(seed))return {invalid:'plane'};
  if(detIdent(H))return {invalid:'singular',upper:idx(H)**2};
  const A=[...G.targets(seed)],near=quotientBall(seed,2,G),hard=[],vertices=[];
  for(const [j,y] of near) {
    if(j===k||G.plane(y))continue;
    const B=[...G.targets(y)];
    if(A.some(a=>a!==j&&B.some(b=>b!==a&&b!==k)))continue;
    const m=protectedMatching(seed,y,G,()=>false,true);
    vertices.push(...m.vertices);
    delete m.vertices;
    hard.push(m);
  }
  return {ordinary:A.length,hard,vertices};
}



import fs from 'node:fs';
const report={};

// Enumerate all choices of two ordinary representatives under the six marked images.
function initialLattices(){
const m=marks(rows4),L=new Set();let bound=0,maxNorm=0;
for(const selected of choose(range(6),2)){
 const reps=[rows4,...selected.map(i=>m[i])];let stage=[[]];
 for(let j=0;j<6;j++){
  if(selected.includes(j))continue;
  const clauses=forms(m[j]).map(v=>[v]);
  for(const x of reps)for(const u of sym(x))for(const sign of [-1,1])
   clauses.push(m[j].map((row,i)=>add(row,u[i],sign)));
  for(const r of clauses.flat())maxNorm=Math.max(maxNorm,r.reduce((s,a)=>s+a*a,0));
  const all=new Map();
  for(const H of stage) for(const C of clauses){
   const h=hnf([...H,...C]);
   if(h.length===4){bound=Math.max(bound,idx(h));continue;}
   if(forms(rows4).slice(0,2).some(v=>contained(h,v)))continue;
   if(detIdent(h)){bound=Math.max(bound,idx(h)**2);continue;}
   all.set(JSON.stringify(h),h);
  }
  stage=[];for(const H of [...all.values()].sort((a,b)=>a.length-b.length||idx(b)-idx(a)))
   if(!stage.some(x=>x.every(row=>contained(H,row))))stage.push(H);
 }
 for(const H of stage)L.add(JSON.stringify(H));
}
report.initial={count:L.size,maxSquaredRowNorm:maxNorm,prunedModulusBound:bound};
assert.deepEqual(report.initial,{count:185,maxSquaredRowNorm:6,prunedModulusBound:25});
return [...L].map(JSON.parse);
}

// Record every plane test and every orbit equality needed by a generic two-parameter chart.
function specializations(old){
report.planes=[];
const two=[...new Set(old.filter(x=>x.length===2).map(canonicalLattice))].map(JSON.parse);
let globalBound=0;
const got=new Set();
for(const H of two){
 const G=orbitAlgebra(H),seed=G.normalize(rows4);
 const layer=(root,r)=>{
  const seen=new Map([[G.key(root),root]]), stage=[root];
  let front=stage;for(let i=0;i<r;i++){let n=[];for(const x of front)for(const y of G.neighbors(x)){const k=G.key(y);if(!seen.has(k)){seen.set(k,y);n.push(y)}}front=n}return [...seen.values()];
 };
 const res=auditLattice(H);assert(res.hard.every(x=>x.deficit===0));
 const packets=[layer(seed,3),res.vertices];
 const skip=new Set(),out=new Set();let bound=0;
 function enter(raw){
  const rows=raw.map(z=>remainder(H,z)).filter(v=>v.some(x=>x));
  if(!rows.length)return;
  const key=rows.map(v=>v.join(',')).sort().join('|');if(skip.has(key))return;skip.add(key);
  const J=hnf([...H,...rows]);
  if(J.length===4){bound=Math.max(bound,idx(J));return;}
  if(forms(rows4).slice(0,2).some(z=>contained(J,z)))return;
  if(detIdent(J)){bound=Math.max(bound,idx(J)**2);return;}
  if(JSON.stringify(J)===JSON.stringify(H))return;
  const ck=canonicalLattice(J);out.add(ck);got.add(ck);
 }
 for(const samples of packets){
  const points=[...new Map(samples.map(x=>[G.key(x),x])).values()],symm=new Map();
  for(const x of points){forms(x).forEach(v=>enter([v]));for(const u of sym(x))for(const s of [u,u.map(neg)]){const y=G.normalize(s);symm.set(y.flat().join(','),y)}}
  for(const x of points)for(const y of symm.values())enter(x.map((w,i)=>add(w,y[i],-1)));
 }
 globalBound=Math.max(globalBound,bound);
 report.planes.push({H,rawClauses:skip.size,bound,generated:out.size});
}
for(const H of old.filter(x=>x.length===3))got.add(canonicalLattice(H));
const types=[...got].map(JSON.parse);
report.lineFamilies={globalBound,indices:types.reduce((o,h)=>(o[idx(h)]=(o[idx(h)]||0)+1,o),{})};
assert.deepEqual(report.lineFamilies,{globalBound:81,indices:{1:117,3:27,5:10}});
return types;
}

function torsionAlternatives(types){
const input={types};
const all=new Set(input.types.map(h=>JSON.stringify(h)));const sat=new Set();
for(const h of input.types.filter(h=>idx(h)>1)){
 const p=idx(h);
 for(let i=0;i<p;i++)for(let j=0;j<p;j++)for(let k=0;k<p;k++){
  if(!i&&!j&&!k)continue;const v=h[0].map((a,z)=>a*i+j*h[1][z]+k*h[2][z]);
  if(v.some(a=>a%p))continue;
  const u=hnf([...h,v.map(a=>a/p)]),c=canonicalLattice(u);
  if(forms(rows4).slice(0,2).some(v=>contained(u,v))||detIdent(u))continue;
  sat.add(c);all.add(c);
 }
}
assert.equal(all.size,154);
const oldReceipt=JSON.parse(fs.readFileSync(new URL('./two-off-plane-orbits-receipt.json',import.meta.url),'utf8'));
const scalars=types.filter(H=>idx(H)===1).map(H=>representative(basis(H)[0]).join(',')).sort();
assert.deepEqual(scalars,oldReceipt.templates.map(x=>x.join(',')).sort());
return types.filter(H=>idx(H)>1);
}
function withPred(seed,y,G){
 const upper=new Set([...sym(seed),...sym(y)].map(G.key));
 const all=[];
 for(const flags of [[true,true],[true,false],[false,true]]) {
  const poss=(x,yes)=>yes?G.neighbors(x).slice(0,3).filter(m=>!upper.has(G.key(m))):[null];
  const a=poss(seed,flags[0]), b=poss(y,flags[1]);
  for(const i of a)for(const j of b){
   const low=new Set();
   for(const m of [i,j]){
    if(!m||G.zero(m[2])&&G.plane(m))continue;
    sym(m).forEach(n=>low.add(G.key(n)));
   }
   const res=protectedMatching(seed,y,G,w=>low.has(G.key(w)),false,flags);
   if(res.deficit)all.push({flags,pi:i?G.key(i):'-',pj:j?G.key(j):'-',...res});
  }
 }
 return all;
}

// An active upper source has a genuine right predecessor on a shortest spelling.
function checkNear(types){
const records=[];
for(const H of types){
 const G=orbitAlgebra(H),seed=G.normalize(rows4),v=auditLattice(H);
 const ball=quotientBall(seed,2,G), residual=[];
 for(const preliminary of v.hard.filter(x=>x.deficit)){
  const neighbor=[...ball].find(([k,y])=>G.key(y)===preliminary.other);
  const remain=withPred(seed,neighbor[1],G);
  residual.push({other:preliminary.other,orbit:neighbor[0],remain});
 }
 records.push({H,ordinary:v.ordinary,hard:v.hard.length,rest:residual});
}
return records;
}
function rightBall(G,seed,depth){
 const stage=[[seed]],visited=new Set([G.key(seed)]);
 for(let j=1;j<=depth;j++){
  const layer=[];
  for(const x of stage[j-1])for(const y of G.neighbors(x).slice(0,3)) {
   const k=G.key(y);if(visited.has(k))continue;visited.add(k);layer.push(y);
  }
  stage.push(layer);
 }
 return stage;
}
function lowerFrom(G,m,j){
 const visit=new Map([[G.key(m),m]]),low=new Set();
 let layer=[m];
 for(let l=0;l<j;l++){
  const next=[];
  for(const x of layer){
   if(l+2<j||!G.zero(x[2])||!G.plane(x)) for(const y of sym(x))low.add(G.key(y));
   for(const y of G.neighbors(x)){const k=G.key(y);if(!visit.has(k)){visit.set(k,y);next.push(y)}}
  }
  layer=next;
 }
 return low;
}

// Test up to three deleted suffix letters along every surviving geodesic direction.
function resolveSuffixes(groups){
report.suffixes=[];
for(const h of groups){
 const G=orbitAlgebra(h.H),seed=G.normalize(rows4),ball=quotientBall(seed,2,G);
 for(const t of h.rest.filter(x=>x.remain.length)){
  const other=[...ball.values()].find(m=>G.key(m)===t.other),roots=[seed,other];
  const upper=new Set(roots.flatMap(sym).map(G.key));
  for(const oldCase of t.remain){
   const flags=oldCase.flags, forbidden=new Set(upper);
   roots.forEach((x,i)=>{if(!flags[i])sym(x).flatMap(G.neighbors).forEach(y=>forbidden.add(G.key(y)))});
   const layers=roots.map(x=>rightBall(G,x,3).map(stage=>new Set(stage.map(G.key))));
   const start=roots.map((x,i)=>flags[i]?G.neighbors(x).slice(0,3).find(w=>G.key(w)===[oldCase.pi,oldCase.pj][i]):null);
   const low=new Set(start.filter(x=>x!==null).flatMap(y=>[...lowerFrom(G,y,1)]));
   let frontier=[{end:start,low}],counts=[];
   for(let j=2;j<=3&&frontier.length;j++){
    const next=[];
    for(const {end,low:prev} of frontier){
     const steps=end.map((x,i)=>x===null?[null]:G.neighbors(x).slice(0,3).filter(y=>layers[i][j].has(G.key(y))));
     for(const a of steps[0])for(const b of steps[1]){
      const low=new Set(prev);
      for(const x of [a,b])if(x!==null)for(const k of lowerFrom(G,x,j))low.add(k);
      if([...forbidden].some(k=>low.has(k)))continue;
      const m=protectedMatching(seed,other,G,y=>low.has(G.key(y)),false,flags);
      if(m.deficit)next.push({end:[a,b],low});
     }
    }
    frontier=next;counts.push(next.length);
    
   }
   assert.equal(frontier.length,0);report.suffixes.push({H:h.H,flags,counts});
  }
 }
}

}

// Cover all overlaps of an ordinary radius-one or exceptional radius-five private packet.
function checkOuter(lines){
report.outer=[];const L=lines.filter(x=>x.ordinary===0);
for(const {H} of L){
 const G=orbitAlgebra(H),seed=G.normalize(rows4),r0=G.orbit(seed),s=protectedMatching(seed,seed,G,()=>false,false,[true,false]);assert.equal(s.deficit,0);assert(s.depth<=1);
 const out=[],S=quotientBall(seed,6,G);let n6=0,n10=0;
 for(const [k,y] of quotientBall(seed,10,G)){
  if(k===r0||G.plane(y))continue;
  if(S.has(k))n6++;
  else if(!G.targets(y).size)n10++;
  else continue;
  const p=protectedMatching(seed,y,G,()=>false);
  if(p.deficit)out.push({k,y,deficit:p.deficit,range:S.has(k)?6:10});
 }
 const near=L.find(x=>JSON.stringify(x.H)===JSON.stringify(H));
 assert.deepEqual(out.map(x=>x.k).sort(),near.rest.map(x=>x.orbit).sort());
 report.outer.push({H,solo:s,n6,n10,sameNearResiduals:out.length});
}

}
const types=specializations(initialLattices());
const torsion=torsionAlternatives(types);
const near=checkNear(torsion);
report.near=near.map(({H,ordinary,hard,rest})=>({H,ordinary,hard,residuals:rest.map(x=>x.remain.length)}));
resolveSuffixes(near);
checkOuter(near);
report.torsionStability={maximumCoordinateDifference:2*maxEntry,maximumTest:maxTest};
assert(2*maxEntry<=348 && maxTest<=138);
assert.equal(report.suffixes.length,3);
assert.equal(report.outer.length,3);
console.log(JSON.stringify(report,null,2));
