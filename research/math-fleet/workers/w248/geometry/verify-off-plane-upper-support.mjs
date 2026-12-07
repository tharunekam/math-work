#!/usr/bin/env node
// Pass the W248 worker directory from source pin 3f56b27d... as argv[2].
// The proof and word files are read beside this verifier.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { gunzipSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import { residuePacket } from './residue-fiber-matching.mjs';
const root=process.argv[2];
if(!root) throw Error('Pass a W248 worker directory containing enumeration/row-fiber and geometry/borel-census.');
const hash=x=>createHash('sha256').update(x).digest('hex');
const inputs=[
  {
    "name": "signed-row-fibers-1025-1051.json",
    "digest": "e8d5dc7e41eb0534b23c9fe37041bbdfdbd2730cc06d606697de13619d415ef5"
  },
  {
    "name": "signed-row-fibers-1052-1078.json",
    "digest": "1a83023e5129316b04d7d13011692b8d4dffd6d65f73aeb25cd2a59bc4ca31e8"
  },
  {
    "name": "signed-row-fibers-1079-1105.json",
    "digest": "442a56de5f03962446a678c344760e6d0e2c2981b54696544ac42f9e19cf2273"
  },
  {
    "name": "signed-row-fibers-1106-1129.json",
    "digest": "b490a99d063dbaaa6423103ef180439cca17e9e61dcc4a793e2db11a98a16c8d"
  },
  {
    "name": "signed-row-fibers-1130-1153.json",
    "digest": "485de6bf67e52157f0c11e8ff133bcb55a410fa0f56652d4ad5541ba9638f7d3"
  },
  {
    "name": "signed-row-fibers-1154-1177.json",
    "digest": "bdb48c3e1dc3e27b2ca28d1843895aebb9ed02703714888ccdafb86c3e3ac5de"
  },
  {
    "name": "signed-row-fibers-1178-1200.json",
    "digest": "6a2754938ae38ba1d0a14fd7f790d962e02c615fc0e7eed39ca96494195b05c3"
  },
  {
    "name": "signed-row-fibers-1201-1210.json",
    "digest": "2cd526867aceec865233da5156407f27656a3d9d02d519720b939712a0e0ea70"
  },
  {
    "name": "signed-row-fibers-1211-1220.json",
    "digest": "dfd0ab371b3067e69ea1c60ba1520b7d30c7f768e22040377bdc30ecbba9f87e"
  },
  {
    "name": "signed-row-fibers-1221-1230.json",
    "digest": "e2c1060f7648e684a6c4bc31c95f737c5e0e59d7382a27f2dd577e32d554b565"
  },
  {
    "name": "signed-row-fibers-1231-1240.json",
    "digest": "41ff6fb60ab2324609b291757f8637571f881889c2dc4303388798d29fac1406"
  },
  {
    "name": "signed-row-fibers-1241-1250.json",
    "digest": "1fde875cd57f4da33d03c8fac91b2066b87739b6bf712f7e80d7e54d7f724204"
  },
  {
    "name": "signed-row-fibers-1251-1260.json",
    "digest": "e57d60f20914d26e09ae2d7c90efb962ba2fe74a2bed4581902385e31b795060"
  },
  {
    "name": "signed-row-fibers-1261-1270.json",
    "digest": "2e56f86c85c48db8cf498b42a5f667378167717902b71181049d8c368741cfaa"
  },
  {
    "name": "signed-row-fibers-1271-1280.json",
    "digest": "0a019b38e7fa3ac43bfe0e20a4ac970b755fb722c3c0a87673e6e4d2d9425924"
  },
  {
    "name": "signed-row-fibers-1281-1290.json",
    "digest": "d1387a7360ccea75bd3297fc64f5c712604f95b5e452bf410b79b9b8d4f8f2f8"
  },
  {
    "name": "signed-row-fibers-1291-1300.json",
    "digest": "38fc90bd20f3d2bc727f271764311662fd342555516b626df20b3666211aec6e"
  },
  {
    "name": "signed-row-fibers-1301-1310.json",
    "digest": "7607c439bb7dddd44d542dd2b9df6ceb95b93a396aa4096753b885a27a431474"
  },
  {
    "name": "signed-row-fibers-1311-1320.json",
    "digest": "e78f05351fd0d292fbb9018e2ac60961221d4571ff4a28221708d55a1ea7fcb3"
  },
  {
    "name": "signed-row-fibers-1321-1330.json",
    "digest": "0186feb85853f8ecbe886b667c830a8210247aec7340e8aae18af4b985e63107"
  },
  {
    "name": "signed-row-fibers-1331-1340.json",
    "digest": "70c20da50a2aab783791522e7f429830182db8cc1b4c0eac7e7502025d32d454"
  },
  {
    "name": "upper-1035.json",
    "digest": "adb8578e8c506703f346c232287f3c308d7ec5e6267a9aff3bac146e59c851e5"
  },
  {
    "name": "upper-1105.json",
    "digest": "9765d04cddca0eb6be990c9b70b6e00bb122bac5b809aec7c2a3e543167da1fe"
  }
];
const sourcePin='3f56b27ddab76cd9114fd0502a3f85b4b1954d9c';
const lowWords=JSON.parse(readFileSync(new URL('./off-plane-upper-word-witnesses.json',import.meta.url),'utf8'));
function verifyWord(w) {
  const {n,d,y,word,lift}=w;
  const letters={s:[0n,-1n,1n,0n],S:[0n,1n,-1n,0n],t:[1n,1n,0n,1n],T:[1n,-1n,0n,1n]};
  const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
  const product=s=>[...s].reduce((m,z)=>mul(m,letters[z]),[1n,0n,0n,1n]);
  assert.equal(word.length,d-1);
  const v=product(word),N=BigInt(n);
  assert.deepEqual(v,lift.map(BigInt));
  assert.deepEqual(v.map(x=>Number((x%N+N)%N)),y);
  const i=[...word].findIndex(l=>l==='s'||l==='S');
  assert(i>=0);
  const other=word.slice(0,i)+(word[i]==='s'?'S':'s')+word.slice(i+1);
  assert.deepEqual(product(other),v.map(x=>-x));
}
lowWords.forEach(verifyWord);
const off=(n,L)=>L.filter(([a,b,c,d])=>a!==d && (a+d)%n!==0);
function classifyOrbits(n, off) {
  const mod=x=>((x%n)+n)%n;
  const packed=([a,b,c,d])=>((a*n+b)*n+c)*n+d;
  const canonical=x=>Math.min(packed(x),packed(x.map(t=>mod(-t))));
  const orbit=([a,b,c,d])=>Math.min(...[[a,b,c,d],[a,-b,-c,d],[d,-b,-c,a],[d,b,c,a]]
    .map(w=>canonical(w.map(mod))));
  const bad=([a,b,c,d])=>a===d || mod(a+d)===0 || b===c || mod(b+c)===0 ||
    [-1,1].some(s=>[-1,1].some(t=>mod(a+s*d+t*c)===0));
  const neighbors=([a,b,c,d])=>[[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c],
    [a+c,b+d,c,d],[a-c,b-d,c,d],[-c,-d,a,b]].map(w=>w.map(mod));
  const upper=new Map(off.map(x=>[orbit(x),x]));
  const packets=new Map();
  for(const [k,x] of upper) {
    const clean=new Set(neighbors(x).filter(w=>!bad(w) && orbit(w)!==k).map(orbit));
    const radius=clean.size?1:5;
    const ball=new Set([k]);
    let frontier=[x];
    for(let j=0;j<radius;j++) {
      const next=[];
      for(const a of frontier) for(const b of neighbors(a)) {
        const key=orbit(b);
        if(!ball.has(key)) {ball.add(key);next.push(b);}
      }
      frontier=next;
    }
    packets.set(k,{radius,ball,free:[...clean].filter(y=>!upper.has(y))});
  }
  const ids=[...packets.keys()];
  const separated=ids.every((k,i)=>ids.slice(i+1).every(l=>{
    const v=packets.get(l).ball;
    return [...packets.get(k).ball].every(y=>!v.has(y));
  }));
  const pairs=new Map();
  function augment(k,visited) {
    for(const y of packets.get(k).free) {
      if(visited.has(y)) continue;
      visited.add(y);
      const p=pairs.get(y);
      if(p===undefined || augment(p,visited)) {pairs.set(y,k);return true;}
    }
    return false;
  }
  for(const k of ids) augment(k,new Set());
  return {orbits:upper.size,largeRadius:[...packets.values()].filter(x=>x.radius===5).length,
           separated,cleanOrbitMatches:pairs.size};
}

function matchUpper(n, sources, high, low, extra, hash) {
  const mod = x => ((x % n) + n) % n;
  const packed = ([a,b,c,d]) => ((a*n+b)*n+c)*n+d;
  const unpack = i => [Math.floor(i/n**3),Math.floor(i/n**2)%n,Math.floor(i/n)%n,i%n];
  const key = v => Math.min(packed(v),packed(v.map(x => mod(-x))));
  const planar = v => v[0]===v[3] || mod(v[0]+v[3])===0;
  const isPlane = k => planar(unpack(k));
  const X = new Set(sources.map(key));
  const U = new Set(high.map(key));
  const lowSet = new Set(low.map(key));
  assert([...X].every(k => !isPlane(k) && U.has(k)));
  assert([...U].every(k => !isPlane(k)));
  assert([...lowSet].every(isPlane));
  const usable = k => isPlane(k) ? lowSet.has(k) : !U.has(k);
  const neighbors = k => {
    const [a,b,c,d]=unpack(k);
    return [[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c],
            [a+c,b+d,c,d],[a-c,b-d,c,d],[-c,-d,a,b]].map(v=>key(v.map(mod)));
  };
  const Q=new Set(),Y=new Set();
  function enclose(y) {
    for (const q of neighbors(y)) if(isPlane(q)) Q.add(q);
  }
  function protectedDestination(y) {
    return neighbors(y).filter(isPlane).every(k=>Q.has(k));
  }
  for(const x of X) for(const y of neighbors(x)) if(usable(y) && !isPlane(y)) Y.add(y);
  for(const y of Y) enclose(y);
  for(const grow of [true,false]) {
    for(const x of [...Q]) for(const y of neighbors(x)) {
      if(!usable(y) || isPlane(y) || !grow && !protectedDestination(y)) continue;
      Y.add(y);
      enclose(y);
    }
  }
  // Two explicit additional off-plane destinations are needed at 1105, radius 47.
  for(const v of extra) {
    const y=key(v);
    assert(usable(y) && !isPlane(y));
    Y.add(y);
    enclose(y);
  }
  for(const q of [...Q]) for(const y of neighbors(q)) {
    if(usable(y) && !isPlane(y) && protectedDestination(y)) Y.add(y);
  }
  const all=new Set([...X,...Q]);
  for(const x of all) for(const y of neighbors(x)) {
    if(usable(y) && isPlane(y) && protectedDestination(y)) Y.add(y);
  }
  const graph=new Map();
  for(const x of all) {
    const adj=[...new Set(neighbors(x).filter(y=>Y.has(y)))];
    adj.sort((a,b)=>Number(isPlane(a))-Number(isPlane(b)));
    graph.set(x,adj);
  }
  const assignment=new Map(), inverse=new Map();
  function augment(x,seen,allowPlane) {
    for(const y of graph.get(x)) {
      if(seen.has(y) || !allowPlane && isPlane(y)) continue;
      seen.add(y);
      const old=assignment.get(y);
      if(old===undefined || augment(old,seen,allowPlane)) {
        assignment.set(y,x);
        inverse.set(x,y);
        return true;
      }
    }
    return false;
  }
  for(const x of all) augment(x,new Set(),false);
  const offPlaneShortfall=all.size-assignment.size;
  for(const x of all) if(!inverse.has(x)) augment(x,new Set(),true);
  assert.equal(assignment.size,all.size);
  assert.equal(inverse.size,all.size);
  for(const y of Y) assert(usable(y) && protectedDestination(y));
  const markedPairs=[...inverse].sort((a,b)=>a[0]-b[0]).map(([x,y])=>{
    assert.equal(assignment.get(y),x);
    const mark=neighbors(x).indexOf(y);
    assert(mark>=0);
    return [unpack(x),mark,unpack(y)];
  });
  return {signedOffSources:sources.length,projectiveOffSources:X.size,projectiveUpper:U.size,
          possiblePlanarCompetitors:Q.size,privateDestinations:Y.size,offPlaneShortfall,
          matched:assignment.size,usedLow:[...assignment.keys()].filter(isPlane).map(unpack),
          sourceSha256:hash(JSON.stringify([...X].sort((a,b)=>a-b).map(unpack))),
          markedPairsSha256:hash(JSON.stringify(markedPairs))};
}

const terminals=[],upper=[];
function checkUpper(n,d,layer,superlevel) {
  // Discard ALL planar source, high, and distance information before matching.
  const x=off(n,layer),u=off(n,superlevel);
  const low=lowWords.filter(w=>w.n===n&&w.d===d).map(w=>w.y);
  const extra=n===1105&&d===47?[[174,442,790,489],[315,649,931,964]]:[];
  const result=matchUpper(n,x,u,low,extra,hash);
  assert.equal(result.usedLow.length,low.length);
  upper.push({n,rank:d,...result});
}
for(const {name,digest} of inputs) {
  const file=JSON.parse(readFileSync(join(root,'enumeration/row-fiber',name),'utf8'));
  const raw=gunzipSync(Buffer.from(file.gzip_base64,'base64'));
  assert.equal(hash(raw),digest);
  assert.equal(file.sha256,digest);
  if(name.startsWith('signed-row-fibers')) {
    for(const line of raw.toString('utf8').trim().split('\n')) {
      const {n,terminal}=JSON.parse(line);
      if(n%2===0)continue;
      const x=off(n,terminal);
      const packet=residuePacket(n,x,x);
      assert(packet.complete);
      terminals.push({n,signed:terminal.length,signedOff:x.length,...classifyOrbits(n,x),packet});
    }
  } else {
    const {n,j,rank,selected}=JSON.parse(raw);
    for(let d=j;d<rank.length;d++) {
      const L=selected.filter(row=>row[0]===d).map(row=>row.slice(1));
      const U=selected.filter(row=>row[0]>=d).map(row=>row.slice(1));
      assert.equal(L.length,rank[d]);
      checkUpper(n,d,L,U);
    }
  }
}
const raw2048=readFileSync(join(root,'geometry/borel-census/2048-exact-four-coordinate-upper-layers.json'));
assert.equal(hash(raw2048),'9f0739e76d3ac17ced056e204410abc911e9dff02d93581e8e744760330d3285');
const e=JSON.parse(raw2048);
e.upper.forEach((layer,i)=>checkUpper(e.n,e.first+i,layer,e.upper.slice(i).flat()));
terminals.sort((a,b)=>a.n-b.n);
upper.sort((a,b)=>a.n-b.n||a.rank-b.rank);
assert.equal(terminals.length,158);
assert.equal(upper.length,16);
console.log(JSON.stringify({sourcePin,terminals,upper}));
