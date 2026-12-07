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
const det2=([a,b,c,d])=>a*d-b*c;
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
function rref(rows) {
  const r=rows.map(v=>v.slice());
  let rank=0;
  for(let j=0;j<4;j++) {
    const i=r.findIndex((v,k)=>k>=rank && v[j]);
    if(i<0)continue;
    [r[rank],r[i]]=[r[i],r[rank]];
    r[rank]=norm(r[rank]);
    for(let k=0;k<r.length;k++) {
      if(k===rank || !r[k][j])continue;
      const a=r[k][j], b=r[rank][j];
      r[k]=norm(r[k].map((x,t)=>x*b-a*r[rank][t]));
    }
    rank++;
  }
  return r.slice(0,rank);
}
function kernel(r) {
  const piv=r.map(v=>v.findIndex(x=>x));
  return range(4).filter(j=>!piv.includes(j)).map(free=>{
    let v=rows4[free].slice();
    for(let i=r.length-1;i>=0;i--) {
      const c=-r[i].reduce((s,x,j)=>s+x*v[j],0);
      v=v.map(x=>x*r[i][piv[i]]);
      v[piv[i]]=c;
      v=norm(v);
    }
    return v;
  });
}
function singular(r) {
  const b=kernel(r);
  return b.every((u,i)=>det2(u)===0 && b.slice(i+1).every(v=>det2(add(u,v))===0));
}
function choose(a,k) {
  if(!k)return [[]];
  return a.flatMap((v,i)=>choose(a.slice(i+1),k-1).map(w=>[v,...w]));
}
function minor(a) {
  if(a.length===1)return a[0][0];
  return a[0].reduce((s,x,j)=>s+(j%2?-x:x)*
    minor(a.slice(1).map(v=>v.filter((_,i)=>i!==j))),0);
}
function primeFactors(m) {
  let n=Math.abs(m);
  const factors=[];
  for(let p=2;p*p<=n;p++) if(n%p===0) {
    factors.push(p);
    while(n%p===0)n/=p;
  }
  if(n>1)factors.push(n);
  return factors;
}

// If a source has at most two ordinary target orbits, choose two marked images
// containing representatives of all of them. The remaining marked images must
// satisfy one of the bad hyperplanes, or agree up to K and sign with the
// source or one of the two chosen representatives.
function poorSourceSpaces() {
  const m=marks(rows4), result=new Map(), allRows=new Map();
  const record=v=>{if(v.some(x=>x)){const n=norm(v);allRows.set(n.join(','),n);}};
  forms(rows4).forEach(record);
  for(const selected of choose(range(6),2)) {
    const reps=[rows4,...selected.map(i=>m[i])];
    let frontier=[[]];
    for(let j=0;j<6;j++) {
      if(selected.includes(j))continue;
      const clauses=forms(m[j]).map(v=>[v]);
      for(const rep of reps)for(const u of sym(rep))for(const s of [-1,1])
        clauses.push(m[j].map((v,i)=>add(v,u[i],s)));
      clauses.flat().forEach(record);
      const candidate=new Map();
      for(const earlier of frontier)for(const clause of clauses) {
        const c=rref([...earlier,...clause]);
        if(c.length<4)candidate.set(JSON.stringify(c),c);
      }
      const viable=[...candidate.values()].filter(c=>
        !forms(rows4).slice(0,2).some(v=>rref([...c,v]).length===c.length) && !singular(c));
      viable.sort((a,b)=>a.length-b.length);
      frontier=[];
      for(const c of viable) {
        if(!frontier.some(r=>r.length<c.length && rref([...c,...r]).length===c.length))frontier.push(c);
      }
    }
    for(const r of frontier)result.set(JSON.stringify(r),r);
  }
  const a=[...allRows.values()], primes=new Set();
  for(let k=1;k<=4;k++)for(const c of choose(range(4),k))for(const r of choose(a,k)) {
    const m=minor(r.map(v=>c.map(i=>v[i])));
    primeFactors(m).forEach(p=>primes.add(p));
  }
  return {spaces:[...result.values()],rowCount:a.length,primes:[...primes].sort((a,b)=>a-b)};
}

let matrixEntryMaximum=0, planeTestMaximum=0;
function algebra(modulus=0) {
  const md=x=>modulus ? (x%modulus+modulus)%modulus : x;
  const normalize=m=>{
    if(!modulus && m[0].length===1) {
      for(const [x] of m)matrixEntryMaximum=Math.max(matrixEntryMaximum,Math.abs(x));
    }
    return m.map(v=>v.map(md));
  };
  const code=m=>normalize(m).flat().join(',');
  const opposite=m=>m.map(neg);
  const key=m=>[code(m),code(opposite(m))].sort()[0];
  const orbit=m=>sym(m).map(key).sort()[0];
  const zero=v=>{
    if(!modulus && v.length===1)planeTestMaximum=Math.max(planeTestMaximum,Math.abs(v[0]));
    return v.every(x=>md(x)===0);
  };
  const plane=m=>forms(m).slice(0,2).some(zero);
  const dirty=m=>forms(m).some(zero);
  const neighbors=m=>marks(m).map(normalize);
  const targets=m=>new Set(neighbors(m).filter(y=>!dirty(y)&&orbit(y)!==orbit(m)).map(orbit));
  return {md,normalize,key,orbit,plane,dirty,neighbors,targets};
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
function matrixMultiply([a,b,c,d],[e,f,g,h]) {
  return [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
}
const scalarCoordinates=m=>m.map(x=>[x]);

// Explicit low vertices around the diagonal normalizer. The inverse and
// reflection symmetries are applied before taking a single bilateral step.
function knownBelow(seed,offset,profile,G) {
  const below=new Set();
  if(offset<0 || seed[0].length!==1)return ()=>false;
  const det=det2(seed.map(v=>v[0]));
  if(Math.abs(det)!==1)return ()=>false;
  const S=[0,-1,1,0];
  function addKnown(m,neighbors) {
    for(const v of sym(scalarCoordinates(m))) {
      below.add(G.key(v));
      if(neighbors)for(const w of G.neighbors(v))below.add(G.key(w));
    }
  }
  for(const e of [-1,1]) {
    const T=[1,e,0,1], Ti=[1,-e,0,1], T2=matrixMultiply(T,T);
    addKnown(matrixMultiply(T,S),offset===0);
    addKnown(matrixMultiply(S,T),offset===0);
    if(profile===1) {
      addKnown(matrixMultiply(S,T2),true);
      addKnown(matrixMultiply(T2,S),true);
    } else if(profile===2) {
      addKnown(matrixMultiply(matrixMultiply(S,T),S),true);
      addKnown(matrixMultiply(matrixMultiply(T,S),Ti),true);
    }
  }
  return m=>below.has(G.key(m.map((v,i)=>i<2?v:v.map(x=>det*x))));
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
function examine(seed,radius,offset=-1,profile=0,rareOnly=false,save=false,modulus=0) {
  const G=algebra(modulus), k0=G.orbit(seed), omission=knownBelow(seed,offset,profile,G);
  if(omission(seed))return [];
  const ordinary0=[...G.targets(seed)], cases=[];
  for(const [k,other] of quotientBall(seed,radius,G)) {
    if(k===k0 || G.plane(other) || omission(other))continue;
    const ordinary1=[...G.targets(other)];
    if(rareOnly && ordinary1.length)continue;
    const f0=ordinary0.filter(y=>y!==k), f1=ordinary1.filter(y=>y!==k0);
    if(f0.some(a=>f1.some(b=>a!==b)))continue;
    cases.push(protectedMatching(seed,other,G,omission,save));
  }
  return cases;
}

// Every specialization where a plane test or projective equality can change.
// For two independent coefficient rows a new kernel can occur modulo p only
// if p divides the gcd of their 2x2 minors.
function specialRatios(vertices,primes) {
  const G=algebra();
  const points=[...new Map(vertices.map(v=>[G.key(v),v])).values()];
  const ratios=new Map(), signedImages=new Map();
  const exc=m=>primeFactors(m).forEach(p=>primes.add(p));
  function record([a,b]) {
    if(!a&&!b)return;
    exc(gcd(a,b));
    const d=norm([b,-a]);
    ratios.set(d.join(','),d);
  }
  for(const x of points) {
    forms(x).forEach(record);
    for(const s of sym(x))for(const m of [s,s.map(neg)])signedImages.set(m.flat().join(','),m);
  }
  for(const x of points)for(const y of signedImages.values()) {
    const rows=x.map((v,i)=>add(v,y[i],-1));
    const v=rows.find(r=>r.some(t=>t));
    if(!v)continue;
    let minors=0;
    for(const a of rows)for(const b of rows)minors=gcd(minors,a[0]*b[1]-a[1]*b[0]);
    if(minors)exc(minors);
    else {exc(rows.flat().reduce(gcd,0));record(v);}
  }
  return [...ratios.values()];
}
function fullBall(seed,distance) {
  const G=algebra(),visited=new Map([[G.key(seed),seed]]);
  let frontier=[seed];
  for(let i=0;i<distance;i++) {
    const next=[];
    for(const x of frontier)for(const y of G.neighbors(x)) {
      const k=G.key(y);
      if(!visited.has(k)){visited.set(k,y);next.push(y);}
    }
    frontier=next;
  }
  return [...visited.values()];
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

function baseClassification() {
  const group=poorSourceSpaces(), planes=group.spaces.filter(r=>r.length===2), lines=group.spaces.filter(r=>r.length===3);
  assert.equal(group.spaces.length,149);
  assert.equal(planes.length,53); assert.equal(lines.length,96); assert.equal(group.rowCount,56);
  assert.deepEqual(group.primes,[2,3,5,7,11,13,17,19]);
  const generic=[],shapes=new Map(),bad=new Set();
  const addShape=m=>{
    if(m[0]===m[3] || m[0]===-m[3] || !det2(m))return;
    const w=representative(m);
    shapes.set(w.join(','),w);
  };
  const put=(base,param)=>{
    for(const [a,b] of param)addShape(base.map(r=>a*r[0]+b*r[1]));
  };
  for(const h of planes) {
    const kernelBasis=kernel(h);
    const base=range(4).map(j=>kernelBasis.map(r=>r[j]));
    assert(Math.max(...base.flat().map(Math.abs))<=3);
    put(base,specialRatios(fullBall(base,3),bad));
    for(const info of examine(base,2,-1,0,false,true)) {
      assert.equal(info.deficit,0);
      assert(info.vertices.flat(2).every(x=>Math.abs(x)<=10));
      put(base,specialRatios(info.vertices,bad));
      const {vertices,...summary}=info;
      generic.push({h,...summary});
    }
  }
  for(const h of lines)addShape(kernel(h)[0]);
  assert.equal(generic.length,8); assert.equal(shapes.size,117);
  assert.deepEqual([...bad].sort((a,b)=>a-b),[2,3,5,7,11,13]);
  const templates=[...shapes.values()].sort((a,b)=>a.join(',').localeCompare(b.join(',')));
  assert(templates.flat().every(x=>Math.abs(x)<=11));
  return {generic,templates};
}

const {generic,templates}=baseClassification();
const rare=[[1,-1,-2,3],[0,1,-1,-2],[0,1,-1,-1]];
function decodeWordControls() {
  const out=[];
  for(const m of templates) {
    for(const v of examine(scalarCoordinates(m),2))if(v.deficit) {
      const det=det2(m);
      assert.equal(Math.abs(det),1);
      const other=v.other.split(',').map(Number);
      const convert=m=>m.map((a,i)=>i<2?a:det*a);
      out.push({m,other,first:convert(m),second:convert(other),deficit:v.deficit});
    }
  }
  assert.equal(out.length,14);
  const S=[0,-1,1,0],T=[1,1,0,1],U=[1,-1,0,1],G=algebra(),words=new Map();
  let layer=[[1,0,0,1]];
  for(let d=0;d<=5;d++) {
    const next=[];
    for(const m of layer) {
      const k=G.key(scalarCoordinates(m));
      if(words.has(k))continue;
      words.set(k,d);
      for(const z of [S,T,U])next.push(matrixMultiply(m,z));
    }
    layer=next;
  }
  for(const v of out) {
    v.lengths=[v.first,v.second].map(m=>words.get(G.key(scalarCoordinates(m))));
    assert(v.lengths.every(t=>Number.isInteger(t)&&t<=5));
  }
  return out;
}
function allFinitePlacements(modulus=0) {
  const rows=[];
  for(const [offset,profile] of [[0,0],[1,1],[1,2]]) {
    const local=templates.flatMap(m=>
      modulus && det2(m)%modulus===0 ? [] :
      examine(scalarCoordinates(m),2,offset,profile,false,false,modulus).map(z=>({m,...z})));
    const overlapping=rare.map(m=>({m,
      near:examine(scalarCoordinates(m),6,offset,profile,false,false,modulus),
      rare:examine(scalarCoordinates(m),10,offset,profile,true,false,modulus)}));
    rows.push({offset,profile,local,overlapping});
  }
  return rows;
}
const arithmetic=allFinitePlacements();
for(const r of arithmetic) {
  assert(r.local.every(v=>v.deficit===0));
  assert(r.overlapping.every(x=>[...x.near,...x.rare].every(v=>v.deficit===0)));
}
const summary=r=>({offset:r.offset,profile:r.profile,ordinaryCollisions:r.local.length,
  corrections:r.local.map(v=>[v.m,v.other,v.depth,v.competitors,v.destinations]),
  nonordinary:r.overlapping.map(z=>({m:z.m,near:z.near.length,rare:z.rare.length}))});
const report={generic,templates,unweightedExceptions:decodeWordControls(),arithmetic:arithmetic.map(summary)};
function wordBounds(words,G) {
  const known=new Set(), alphabet={t:[1,1,0,1],T:[1,-1,0,1],s:[0,-1,1,0]};
  for(const word of words) {
    for(let first=0;first<word.length;first++)for(let end=first+3;end<=word.length;end++) {
      const factor=word.slice(first,end);
      const [a,b,c,d]=[...factor].reduce((m,l)=>matrixMultiply(m,alphabet[l]),[1,0,0,1]);
      const inverse=scalarCoordinates([d,-b,-c,a]);
      for(const relative of sym(inverse)) {
        for(const y of quotientBall(relative,factor.length-3,G).values())
          for(const u of sym(y))known.add(G.key(u));
      }
    }
  }
  return q=>known.has(G.key(q));
}
function twoBelowCenter() {
  const G=algebra(), short=scalarCoordinates([0,1,-1,-1]), shortOrbit=G.orbit(short);
  const primary=[[4,['stttt','tttts']],[3,['sttts']],[2,['stts']],[1,['stsTstsT']]];
  const secondary=[['singleton','TstsT'],['change','ttsTT'],['straight','ttstt']];
  const result=[];
  for(const [maximum,samples] of primary)for(const [type,sample] of secondary) {
    if((maximum===1 && type!=='singleton')||(maximum===2 && type==='straight'))continue;
    const words=[...samples,sample],low=wordBounds(words,G);
    const alone=protectedMatching(short,short,G,low,false,[true,false]);
    assert.equal(alone.deficit,0); assert(alone.depth<=1);
    const cases=[];
    for(const [radius,rareOnly] of [[6,false],[10,true]]) {
      let checked=0,maxDepth=0;
      for(const [k,B] of quotientBall(short,radius,G)) {
        if(k===shortOrbit||G.plane(B)||low(B)||(rareOnly&&G.targets(B).size))continue;
        const v=protectedMatching(short,B,G,low);
        assert.equal(v.deficit,0);
        checked++;maxDepth=Math.max(maxDepth,v.depth);
      }
      cases.push({radius,rareOnly,checked,maxDepth});
    }
    result.push({maximum,type,words,alone,cases});
  }
  assert.equal(result.length,9);
  return result;
}
report.twoBelowCenter=twoBelowCenter();
report.threeBelowCenter=protectedMatching(scalarCoordinates([0,1,-1,-2]),
  scalarCoordinates([0,1,-1,-1]),algebra(),()=>false,false,[true,false]);
assert.deepEqual([report.threeBelowCenter.sourceOrbitPoints,report.threeBelowCenter.competitors,
  report.threeBelowCenter.destinations,report.threeBelowCenter.deficit],[4,26,36,0]);
report.stability={matrixEntryMaximum,planeTestMaximum,cutoff:Math.max(2*matrixEntryMaximum,planeTestMaximum)};
console.log(JSON.stringify(report));
