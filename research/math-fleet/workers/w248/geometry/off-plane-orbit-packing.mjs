#!/usr/bin/env node
// Finite algebraic and matching certificates for the marked matrices
// in off-plane-orbit-packing.md. Run with Node 18+.
import assert from 'node:assert/strict';
import { residuePacket } from './residue-fiber-matching.mjs';

function gcd(a, b) {
  return b ? gcd(b, a % b) : Math.abs(a);
}
const positiveMod = (x, n) => ((x % n) + n) % n;
const neg = v => v.map(x => -x);
const add = (v, w, sign = 1) => v.map((x, i) => x + sign * w[i]);
const identityRows = [[1,0,0,0], [0,1,0,0], [0,0,1,0], [0,0,0,1]];

function signedSymmetries([a,b,c,d]) {
  return [[a,b,c,d], [a,neg(b),neg(c),d],
          [d,neg(b),neg(c),a], [d,b,c,a]];
}
function marked([a,b,c,d]) {
  return [[a,add(b,a),c,add(d,c)], [a,add(b,a,-1),c,add(d,c,-1)],
          [b,neg(a),d,neg(c)], [add(a,c),add(b,d),c,d],
          [add(a,c,-1),add(b,d,-1),c,d], [neg(c),neg(d),a,b]];
}
function forbiddenPlanes([a,b,c,d]) {
  return [add(a,d), add(a,d,-1), add(b,c), add(b,c,-1),
          ...[-1,1].flatMap(s => [-1,1].map(t => add(add(a,d,s),c,t)))];
}

// Row Hermite normal form computed only by integral unimodular row operations.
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

function classify() {
  const planes = forbiddenPlanes(identityRows).slice(0,2);
  let current = [[]];
  const stages = [];
  for (const mark of marked(identityRows)) {
    const clauses = forbiddenPlanes(mark).map(v => [v]);
    for (const image of signedSymmetries(identityRows)) {
      for (const sign of [-1,1]) {
        clauses.push(mark.map((v,j) => add(v,image[j],sign)));
      }
    }
    // A raw row has Euclidean norm at most sqrt(6).
    assert(clauses.flat().every(v => v.reduce((t,x) => t+x*x,0) <= 6));
    const seen = new Map();
    for (const old of current) {
      for (const clause of clauses) {
        const h = oddHermite([...old,...clause]);
        if (h.length < 4) seen.set(JSON.stringify(h),h);
      }
    }
    const viable = [...seen.values()].filter(h =>
      !planes.some(row => rowBelongs(h,row)) && !singularSpace(h));
    viable.sort((u,v) => u.length-v.length || index(v)-index(u));
    current = [];
    for (const h of viable) {
      if (!current.some(old => old.every(row => rowBelongs(h,row)))) current.push(h);
    }
    stages.push([viable.length,current.length]);
  }
  return {stages, components: current.map(h => ({h,index:index(h),basis:nullBasis(h)}))};
}

// Pair [r,s] encodes r*d+s*c with ord(c)=3. One-dimensional cases use s=0.
function privateMatching(source) {
  let largest = 0;
  const pair = ([r,s]) => {
    largest = Math.max(largest,Math.abs(r));
    return [r,positiveMod(s,3)];
  };
  const addPair = (v,w,sign=1) => pair([v[0]+sign*w[0],v[1]+sign*w[1]]);
  const negPair = v => pair([-v[0],-v[1]]);
  const id = v => JSON.stringify(v);
  const canonical = v => {
    const oppos = v.map(negPair);
    return id(oppos) < id(v) ? oppos : v;
  };
  const key = v => id(canonical(v));
  const sym = ([a,b,c,d]) => [[a,b,c,d],[a,negPair(b),negPair(c),d],
                               [d,negPair(b),negPair(c),a],[d,b,c,a]];
  const neighbors = ([a,b,c,d]) => [
    [a,addPair(b,a),c,addPair(d,c)], [a,addPair(b,a,-1),c,addPair(d,c,-1)],
    [b,negPair(a),d,negPair(c)], [addPair(a,c),addPair(b,d),c,d],
    [addPair(a,c,-1),addPair(b,d,-1),c,d], [negPair(c),negPair(d),a,b]
  ];
  const planar = ([a,b,c,d]) => id(a) === id(d) || id(a) === id(negPair(d));
  const orbit = new Map(sym(source).map(x => [key(x),canonical(x)]));
  const usable = y => !planar(y) && !orbit.has(key(y));
  const dest = new Map();
  for (const x of orbit.values()) {
    for (const y of neighbors(x)) if (usable(y)) dest.set(key(y),canonical(y));
  }
  const competitors = new Map();
  function recordCompetitors(y) {
    for (const q of neighbors(y)) {
      if (planar(q)) competitors.set(key(q),canonical(q));
    }
  }
  for (const y of dest.values()) recordCompetitors(y);
  // First expand freely from distance 2 to 3 and enclose its planar competitors
  // at distance 4. Then admit only extra destinations whose competitors are
  // already enclosed. All targets are within distance 5.
  for (const permitNew of [true,false]) {
    for (const q of [...competitors.values()]) {
      for (const y of neighbors(q)) {
        if (!usable(y)) continue;
        const others = neighbors(y).filter(planar);
        if (!permitNew && !others.every(w => competitors.has(key(w)))) continue;
        dest.set(key(y),canonical(y));
        recordCompetitors(y);
      }
    }
  }
  const sources = new Map([...orbit,...competitors]);
  const pairs = new Map();
  function augment(x,visited) {
    for (const y of neighbors(x)) {
      const k = key(y);
      if (!dest.has(k) || visited.has(k)) continue;
      visited.add(k);
      const previous = pairs.get(k);
      if (previous === undefined || augment(sources.get(previous),visited)) {
        pairs.set(k,key(x));
        return true;
      }
    }
    return false;
  }
  for (const x of sources.values()) augment(x,new Set());
  assert.equal(new Set(pairs.values()).size,pairs.size);
  for (const [y,x] of pairs) assert(neighbors(sources.get(x)).some(w => key(w) === y));
  for (const y of dest.values()) {
    assert(usable(y));
    assert(neighbors(y).filter(planar).every(q => competitors.has(key(q))));
  }
  return {orbit:orbit.size,competitors:competitors.size,targets:dest.size,
          matched:pairs.size,largest,complete:pairs.size === sources.size};
}

function checkFinite(n, expose=false) {
  const mod = x => positiveMod(x,n);
  const pack = ([a,b,c,d]) => ((a*n+b)*n+c)*n+d;
  const unpack = v => [Math.floor(v/n**3), Math.floor(v/n**2)%n, Math.floor(v/n)%n, v%n];
  function neighbors([a,b,c,d]) {
    return [[b,mod(-a),d,mod(-c)], [mod(-b),a,mod(-d),c],
            [a,mod(a+b),c,mod(c+d)], [a,mod(b-a),c,mod(d-c)],
            [mod(-c),mod(-d),a,b], [c,d,mod(-a),mod(-b)],
            [mod(a+c),mod(b+d),c,d], [mod(a-c),mod(b-d),c,d]];
  }
  let expected = n**3, cofactor = n;
  for (let p=2; p<=cofactor; p++) {
    if (cofactor%p) continue;
    expected = expected/(p*p)*(p*p-1);
    while (cofactor%p === 0) cofactor /= p;
  }
  const heights = new Uint8Array(n**4), queue = new Uint32Array(expected);
  queue[0] = pack([1,0,0,1]);
  heights[queue[0]] = 1;
  const ranks = [1];
  let tail = 1;
  for (let i=0; i<tail; i++) {
    const v=queue[i], nextHeight=heights[v]+1;
    for (const y of neighbors(unpack(v)).slice(0,4)) {
      const k=pack(y);
      if (heights[k]) continue;
      heights[k]=nextHeight;
      queue[tail++]=k;
      ranks[nextHeight-1]=(ranks[nextHeight-1]||0)+1;
    }
  }
  assert.equal(tail,expected);
  const last=ranks.length-1;
  function verifyLayer(d) {
    const ends=ranks.slice(0,d+1).reduce((a,b) => a+b,0);
    const assignment=new Map();
    function augment(x,visited) {
      for (const y of neighbors(unpack(x))) {
        const k=pack(y);
        if (heights[k]!==d || visited.has(k)) continue;
        visited.add(k);
        const previous=assignment.get(k);
        if (previous===undefined || augment(previous,visited)) {
          assignment.set(k,x);
          return true;
        }
      }
      return false;
    }
    for (const x of queue.slice(ends-ranks[d],ends)) augment(x,new Set());
    for (const [y,x] of assignment) {
      assert.equal(heights[y],d);
      assert.equal(heights[x],d+1);
      assert(neighbors(unpack(x)).some(v=>pack(v)===y));
    }
    assert.equal(new Set(assignment.values()).size,assignment.size);
    if (n>=5) assert.equal(assignment.size,ranks[d]);
    return {d,source:ranks[d],previous:ranks[d-1],matched:assignment.size};
  }
  const result={n,group:tail,last:verifyLayer(last),previous:verifyLayer(last-1)};
  if (expose) {
    const lastStart=tail-ranks[last], previousStart=lastStart-ranks[last-1];
    result.term=Array.from(queue.slice(lastStart),unpack);
    result.pen=Array.from(queue.slice(previousStart,lastStart),unpack);
    if(n===65 || n===69) {
      result.third=Array.from(queue.slice(previousStart-ranks[last-2],previousStart),unpack);
      const diagonal=result.term.find(([a,b,c,d])=>b===0 && c===0);
      const [a,,,d]=diagonal, signed=v=>heights[pack(v)]-1;
      const t3=signed([a,mod(3*a),0,d]),t4=signed([a,mod(4*a),0,d]);
      const st2s=signed([a,0,mod(-2*d),d]);
      assert.equal(t3,last-3); assert.notEqual(t4,last-2); assert.notEqual(st2s,last-2);
      result.shortOrbitHeights={diagonal,z:last,t3,t4,st2s};
    }
  }
  return result;
}

const result=classify();
assert.deepEqual(result.stages,[[8,8],[36,32],[86,62],[64,58],[52,52],[40,40]]);
const summary={saturated:0,torsion:0,short:0,certificate:0};
const shortWords=new Set([[0,1,-1,-1],[0,1,-1,1],[1,1,-1,0],[1,-1,1,0]].map(JSON.stringify));
const symbolic=[];
for (const z of result.components) {
  assert.equal(z.h.length,3);
  let x,short=false;
  if (z.index===1) {
    summary.saturated++;
    const w=z.basis[0];
    const delta=det2(w);
    assert.equal(Math.abs(delta),1);
    const relative=primitive(w.map((a,i)=>i<2?a:delta*a));
    short=shortWords.has(JSON.stringify(relative));
    x=w.map(a=>[a,0]);
  } else {
    assert.equal(z.index,3);
    summary.torsion++;
    const h=z.h;
    assert.deepEqual(h[0].slice(0,2),[1,0]);
    assert.deepEqual(h[1].slice(0,2),[0,1]);
    assert.deepEqual(h[2],[0,0,3,0]);
    assert.equal(Math.abs(h[0][3]),1);
    x=[[-h[0][3],positiveMod(-h[0][2],3)],[-h[1][3],positiveMod(-h[1][2],3)],[0,1],[1,0]];
  }
  const certificate=privateMatching(x);
  if (short) {
    assert(!certificate.complete);
    summary.short++;
  } else {
    assert(certificate.complete);
    summary.certificate++;
  }
  assert(certificate.largest<=(z.index===1?29:10));
  symbolic.push({...z,short,certificate});
}
assert.deepEqual(summary,{saturated:24,torsion:16,short:8,certificate:32});
const finite=[];
for(let n=3;n<=59;n+=2) finite.push(checkFinite(n));

function nineOrbitControls() {
  const marks=[[0,-1,1,0],[1,1,0,1],[1,-1,0,1]];
  const opposite=[0,2,1], start=[1,0,0,1];
  const mul=([a,b,c,d],[e,f,g,h]) => [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
  let checked=0;
  function walk(v,previous,depth) {
    if (depth===4) return;
    marks.forEach((g,i)=>{
      if (previous>=0 && i===opposite[previous]) return;
      const w=mul(v,g);
      assert(w[1]!==0 || w[2]!==0 || w[0]!==w[3] || Math.abs(w[0])!==1);
      checked++;
      walk(w,i,depth+1);
    });
  }
  walk(start,-1,0);
  const bounds=[];
  for(let t=3;t<=9;t++) {
    const bound=Math.ceil(36*t*t/(6*t+t*(t-1)+2*Math.floor(t*t/4)));
    assert(bound>=t+9);
    bounds.push(bound);
  }
  return {reducedWords:checked,hallBounds:bounds};
}


const numerical=[];
for(let n=61;n<=79;n+=2) {
  const z=checkFinite(n,true);
  const last=residuePacket(n,z.term,z.term,n===75);
  const previous=residuePacket(n,z.pen,[...z.pen,...z.term],n===71);
  assert(last.complete && previous.complete);
  const item={n,order:z.group,last,previous};
  if (z.third) {
    const labels=v=>[v.join(','),v.map(x=>positiveMod(-x,n)).join(',')].sort()[0];
    const high=new Set([...z.term,...z.pen,...z.third].map(labels));
    const all=new Set(z.third.map(labels)),available=new Set();
    for(const k of all) {
      const v=k.split(',').map(Number).map(x=>[x]);
      for(const y of marked(v)) {
        const w=y.map(a=>positiveMod(a[0],n));
        if(w[0]===w[3] || positiveMod(w[0]+w[3],n)===0 || high.has(labels(w))) continue;
        available.add(labels(w));
      }
    }
    assert.equal(all.size,6); assert.equal(available.size,4);
    item.thirdOffPlaneLimit={sources:[...all],offPlaneDestinations:[...available],heights:z.shortOrbitHeights};
  }
  numerical.push(item);
}

const output={numerical,stages:result.stages,summary,symbolic,finite,nineOrbit:nineOrbitControls()};
console.log(JSON.stringify(output));
