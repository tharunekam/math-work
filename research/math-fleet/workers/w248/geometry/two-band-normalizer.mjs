#!/usr/bin/env node
// Bound actual signed distances in two consecutive band layers at a diagonal normalizer.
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
let attainedSuccessfulDepth=0;
function protectedMatching(seed,other,G,below,save=false,active=[true,true],above=()=>false) {
  const upper=new Set([...sym(seed),...sym(other)].map(G.key));
  const sources=new Map([...(active[0]?sym(seed):[]),...(active[1]?sym(other):[])]
    .map(w=>[G.key(w),w]));
  const available=y=>(!G.plane(y)||below(y))&&!upper.has(G.key(y));
  const competing=q=>G.plane(q)&&!below(q)&&!above(q);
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
  if(!answer.deficit)attainedSuccessfulDepth=Math.max(attainedSuccessfulDepth,answer.depth);
  return answer;
}
import fs from 'node:fs';
const G=algebra(),sc=m=>m.map(x=>[x]);
function getChart(radius){
 const bs=quotientBall(sc([1,0,0,1]),radius+1,G),keys=[...bs.keys()],N=keys.length,ind=new Map(keys.map((k,i)=>[k,i]));
 const mats=[...bs.values()], nb=mats.map(x=>G.neighbors(x).map(y=>ind.get(G.orbit(y))??-1));
 const plane=mats.map(G.plane),tags=Array.from({length:N},(_,i)=>i),center=ind.get(G.orbit(sc([1,0,0,1])));
 const qkey=new Map();
 for(let i=0;i<N;i++)for(const x of sym(mats[i]))qkey.set(G.key(x),i);
 return {N,nb,plane,tags,center,find:m=>qkey.get(G.key(m))??-1,maxEnt:Math.max(...mats.flat(2).map(Math.abs))};
}
const C=getChart(3),old=JSON.parse(fs.readFileSync(new URL('./two-off-plane-orbits-receipt.json',import.meta.url)));
function infer(a,b,flags,offset,more=[]){
 const {N,nb,plane,center}=C,ids=[C.find(a),C.find(b)],L=new Int16Array(N).fill(-100),U=new Int16Array(N).fill(100);
 const fix=(i,v)=>{if(i<0)return true; L[i]=Math.max(L[i],v);U[i]=Math.min(U[i],v);return L[i]<=U[i]};
 if(!fix(center,offset)||ids.some((i,k)=>!fix(i,flags[k]?0:1)))return null;
 for(const [i,d] of more)if(!fix(i,d))return null;
 const isBand=new Set(ids);
 let changed=true;
 while(changed){
  changed=false;
  for(let i=0;i<N;i++){
   let l=L[i],u=U[i];
   const vs=nb[i];for(const y of vs)if(y>=0){l=Math.max(l,L[y]-1);u=Math.min(u,U[y]+1)}
   for(const off of [0,3]){
    const a=vs[off],b=vs[off+1],c=vs[off+2];
    if(a>=0&&b>=0&&c>=0)l=Math.max(l,1+Math.min(L[a],L[b],L[c]));
   }
   if(!plane[i]&&!isBand.has(i)){
    if(l===0||l===1)l=2;
    if(u===0||u===1)u=-1;
   }
   if(l>u)return null;
   if(l!==L[i]||u!==U[i]){L[i]=l;U[i]=u;changed=true}
  }
 }
 return {L,U};
}
function domainMatch(a,b,flags,z){
 const lo=m=>{const i=C.find(m);return i>=0&&z.U[i]<0},hi=m=>{const i=C.find(m);return i>=0&&z.L[i]>0};
 return protectedMatching(a,b,G,lo,false,flags,hi);
}
function test(a,b,tags='near'){
 const no=G.orbit(a)===G.orbit(b);
 const failures=[],summary={impossible:0,matched:0};
 for(const flags of no?[[true,true]]:[[true,true],[true,false],[false,true]])for(let offset=3;offset<=7;offset++){
  const z=infer(a,b,flags,offset);
  if(!z){summary.impossible++;continue;}
  const M=domainMatch(a,b,flags,z);
  if(M.deficit)failures.push({flags,offset,deficit:M.deficit});else summary.matched++;
 }
 return {...summary,failures};
}

const result={chart:{orbits:C.N,maxEntry:C.maxEnt},near:[],outer:[]};
for(const x of old.unweightedExceptions){
 const v=test(sc(x.first),sc(x.second));
 assert.equal(v.failures.length,0);
 result.near.push({first:x.first,second:x.second,impossible:v.impossible,matched:v.matched});
}
const rare=[[1,-1,-2,3],[0,1,-1,-2],[0,1,-1,-1]];
for(const m of rare){
 const a=sc(m),ball=quotientBall(a,6,G),u=G.orbit(a),all=quotientBall(a,10,G);
 const solo=protectedMatching(a,a,G,()=>false,false,[true,false]);
 if(m===rare[2])assert.equal(solo.deficit,2);
 else {assert.equal(solo.deficit,0);assert(solo.depth<=1);}
 const stats={total:0,rankFreeFailures:0,impossible:0,matched:0};
 for(const [k,b] of all){
  if(G.plane(b)||(!ball.has(k)&&G.targets(b).size))continue;
  stats.total++;
  const raw=protectedMatching(a,b,G,()=>false);
  if(!raw.deficit)continue;
  stats.rankFreeFailures++;
  const ans=test(a,b);
  assert(!ans.failures.length);
  stats.impossible+=ans.impossible;stats.matched+=ans.matched;
 }
 result.outer.push({matrix:m,soloDepth:solo.depth,soloDeficit:solo.deficit,...stats});
}
result.stability={matrixEntryMaximum,planeTestMaximum};
assert(Math.max(2*matrixEntryMaximum,planeTestMaximum)<=378);
result.maximumSuccessfulPrivateDepth=attainedSuccessfulDepth;
console.log(JSON.stringify(result,null,2));


