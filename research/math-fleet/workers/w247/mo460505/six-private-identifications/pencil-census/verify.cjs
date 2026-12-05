'use strict';

function countRootedFillings(dirs,fixed){
  const points=dirs.flatMap(x=>[2*x-1,2*x]),signature=r=>r.slice().sort((a,b)=>a-b).join(',');
  const compulsory=new Set(fixed.map(signature)),triples=[],incident=Array.from({length:144},()=>[]),taken=new Uint8Array(144);let initial=0;
  for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++){
    if((i>>1)===(j>>1)||(i>>1)===(k>>1)||(j>>1)===(k>>1))continue;
    const pairs=[12*i+j,12*i+k,12*j+k],idx=triples.length;triples.push(pairs);
    pairs.forEach(e=>incident[e].push(idx));
    if(compulsory.has(signature([points[i],points[j],points[k]]))){
      initial++;for(const e of pairs){if(taken[e])throw Error('two compulsory triples on one pair');taken[e]=1;}
    }
  }
  if(initial!==compulsory.size)throw Error('compulsory triple outside candidate system');
  function count(size){
    if(size===20)return 1;let pivot=null;
    for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)if((i>>1)!==(j>>1)&&!taken[12*i+j]){
      const candidates=incident[12*i+j].filter(k=>triples[k].every(e=>!taken[e]));
      if(!candidates.length)return 0;
      if(!pivot||candidates.length<pivot.length)pivot=candidates;
    }
    let sum=0;for(const k of pivot){for(const e of triples[k])taken[e]=1;sum+=count(size+1);for(const e of triples[k])taken[e]=0;}return sum;
  }
  return count(initial);
}

function forcedComponents(V,central){
  const graph=new Map();
  for(const S of V.signedSections)for(const r of V.template){
    const labels=r.map(i=>Math.abs(S[i]));
    if(!labels.includes(central))continue;
    const [x,y]=labels.filter(p=>p!==central);
    for(const[a,b]of [[x,y],[y,x]]){
      if(!graph.has(a))graph.set(a,new Set());
      graph.get(a).add(b);
    }
  }
  const seen=new Set(),parts=[];
  for(const x of graph.keys())if(!seen.has(x)){
    const q=[x];seen.add(x);
    for(let i=0;i<q.length;i++)for(const p of graph.get(q[i]))if(!seen.has(p)){seen.add(p);q.push(p);}
    parts.push(q.sort((a,b)=>a-b));
  }
  return parts.sort((a,b)=>b.length-a.length||a[0]-b[0]);
}

function pencilGraph(V,groups,c,extraBlocks=[]){
 const tri=groups.filter(a=>a.length===3),pairs=groups.filter(a=>a.length===2),used=new Set(groups.flat().concat(c)),extra=Array.from({length:66},(_,i)=>i+1).filter(t=>!used.has(t));
 const primary=V.rootBlocks.slice(0,3),lines=V.signedSections.map(S=>V.template.map(r=>r.map(i=>Math.abs(S[i])).sort((a,b)=>a-b).join(','))),support=V.signedSections.map(S=>S.map(Math.abs));
 function allowed(B){return extraBlocks.every(p=>p.filter(x=>B.includes(x)).length<=1) && primary.every(p=>p.includes(c)||p.filter(x=>B.includes(x)).length<=1)&&support.every((S,i)=>{const a=S.filter(x=>B.includes(x));return a.length<2||a.length===3&&lines[i].includes(a.sort((x,y)=>x-y).join(','));});}
 const compatible=tri.map(T=>pairs.map((P,i)=>allowed([c,...T,...P])?i:-1).filter(i=>i>=0)),last=[];
 for(let i=0;i<pairs.length;i++)for(let j=0;j<i;j++)if(allowed([c,...pairs[i],...pairs[j],...extra]))last.push([i,j]);
 const memo=new Map();function count(i,mask){let key=4096*i+mask;if(memo.has(key))return memo.get(key);if(i===10)return last.some(([p,q])=>!(mask>>p&1)&&!(mask>>q&1))?1:0;let n=0;for(const j of compatible[i])if(!(mask>>j&1))n+=count(i+1,mask|1<<j);memo.set(key,n);return n;}
 return {c,tri,pairs,extra,compatible,last,count:count(0,0)};
}

function weightedPencils(V,graph,B,f){
 const cache=new Map(),hist={};function weight(dirs){dirs=dirs.slice().sort((a,b)=>a-b);const k=dirs.join(',');if(cache.has(k))return cache.get(k);let S=new Set([0,...dirs.flatMap(x=>[2*x-1,2*x])]);const fixed=B.filter(r=>!r.includes(0)&&r.every(x=>S.has(x)));const q=f(dirs,fixed);cache.set(k,q);hist[q]=(hist[q]??0)+1;return q;}
 const g=graph;const w=g.compatible.map((ls,i)=>ls.map(j=>[j,weight([g.c,...g.tri[i],...g.pairs[j]])]));const last=g.last.map(([a,b])=>[a,b,weight([g.c,...g.pairs[a],...g.pairs[b],...g.extra])]);let memo=new Map();
 function dp(i,mask){let k=4096*i+mask;if(memo.has(k))return memo.get(k);let n=0n;if(i===10){for(const [a,b,k] of last)if(!(mask>>a&1)&&!(mask>>b&1))n+=BigInt(k);}else for(const[j,k]of w[i])if(!(mask>>j&1))n+=BigInt(k)*dp(i+1,mask|1<<j);memo.set(k,n);return n;}
 const fact=V.rootBlocks.slice(0,3).map(block=>BigInt(weight(block)));const fixed=V.rootBlocks.slice(0,3).map((block,i)=>block.includes(g.c)?fact[i]:1n).reduce((a,b)=>a*b,1n);let total=dp(0,0);return {central:g.c,projectedPencils:g.count,candidateDomains:cache.size,chartCounts:hist,fixedCharts:fact.map(String),pencilAndEightSections:String(total*fixed),withThirdForcedRootPlane:String(total*fact.reduce((a,b)=>a*b,1n)),dpStates:memo.size};
}

const fs = require('node:fs');
const path = require('node:path');
const V = JSON.parse(fs.readFileSync(path.join(__dirname,'../witness.json'),'utf8'));
const signed = x => x > 0 ? 2*x-1 : -2*x;
const B = Array.from({length:66},(_,i)=>[0,2*i+1,2*i+2]).concat(V.signedSections.flatMap(S=>V.template.map(r=>r.map(i=>signed(S[i])))));
const result = [1,2,3].map(c=>{
  const parts=forcedComponents(V,c);
  if(parts.filter(a=>a.length===5).length!==2 || parts.filter(a=>a.length===3).length!==10 || parts.filter(a=>a.length===2).length!==12 || parts.length!==24)throw Error('component counts');
  const g=pencilGraph(V,parts,c);
  const full=weightedPencils(V,g,B,countRootedFillings);
  const fixedOtherPencils=V.rootBlocks.filter(block=>!block.includes(c));
  full.withOtherTwoPencilsFixed=pencilGraph(V,parts,c,fixedOtherPencils).count;
  return full;
});
console.log(JSON.stringify(result,null,2));
