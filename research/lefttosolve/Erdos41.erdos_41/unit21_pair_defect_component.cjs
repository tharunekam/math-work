'use strict';

// Exact connected component for changing up to two nonzero sites in one move.
// Every state is increasing, starts with zero, and satisfies all rank-cubic deadlines.
function pairDefectComponent(starts,bound,limit,insertionVector) {
  if(!starts.length||!Number.isSafeInteger(bound)||bound<0||!Number.isSafeInteger(limit)||limit<1)
    throw Error('invalid component parameters');
  const n=starts[0].length,cap=n**3,queue=[],seen=new Map(),memo=new Set(),freq=Array(bound+1).fill(0);
  let smallest=Infinity,bestRow=null,possiblePairs=0,acceptedPairs=0;
  const fits=a=>a.every((x,i)=>Number.isSafeInteger(x)&&x>=0&&x<=(i+1)**3&&(!i||a[i-1]<x));
  function counts(a) {
    const mask=new Uint16Array(3*cap+1),pairs=[];let e=0;
    for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++){
      const p=a[i]+a[j];pairs.push(p);
      for(let k=j;k<a.length;k++)e+=mask[p+a[k]]++;
    }
    return {a,mask,pairs,e};
  }
  function accept(a,e) {
    const key=a.join(',');if(seen.has(key))return;
    if(!fits(a)||a[0]!==0||a.length!==n||e>bound||counts(a).e!==e)throw Error('independent triple audit failed');
    if(e<smallest){smallest=e;bestRow=a.slice();}
    seen.set(key,queue.length);queue.push(a);freq[e]++;
  }
  for(const a of starts)accept(a,counts(a).e);
  const changed=new Int32Array((n+1)*(n+2)/2);
  function score(s,y) {
    let nadd=0,e=s.e;
    function insert(z){e+=s.mask[z]++;changed[nadd++]=z;return e<=bound;}
    for(const p of s.pairs)if(!insert(y+p))break;
    if(e<=bound)for(const a of s.a)if(!insert(2*y+a))break;
    if(e<=bound)insert(3*y);
    for(let i=0;i<nadd;i++)s.mask[changed[i]]--;
    return e;
  }
  function explore(base) {
    const key=base.join(',');if(memo.has(key))return;memo.add(key);
    const scores=insertionVector(base,cap),old=new Set(base),legal=[];
    for(let x=1;x<=cap;x++)if(!old.has(x)&&scores[x]<=bound)legal.push(x);
    for(let i=0;i+1<legal.length;i++){
      const x=legal[i],a=[...base,x].sort((u,v)=>u-v),pos=a.indexOf(x);
      if(x>(pos+1)**3||a.some((v,k)=>v>(k+2)**3))continue;
      const s=counts(a);
      if(s.e!==scores[x])throw Error('singleton and direct energies differ');
      for(let j=i+1;j<legal.length;j++){
        const y=legal[j],b=[...a,y].sort((u,v)=>u-v);
        if(!fits(b))continue;possiblePairs++;
        const e=score(s,y);if(e<=bound){acceptedPairs++;accept(b,e);}
      }
    }
  }
  let processed=0;
  for(;processed<queue.length&&processed<limit&&smallest>0;processed++){
    const a=queue[processed];
    for(let i=1;i<n;i++)for(let j=i+1;j<n;j++)explore(a.filter((_,k)=>k!==i&&k!==j));
  }
  return {rank:n,energyBound:bound,processed,discovered:queue.length,complete:processed===queue.length,
    distinctRetainedBases:memo.size,possiblePairs,acceptedPairs,frequency:freq,minimum:smallest,
    bestRow,states:queue};
}

if(typeof require!=='undefined'&&require.main===module){
  const [seedFile,t,budget]=process.argv.slice(2);
  const seeds=JSON.parse(require('node:fs').readFileSync(seedFile,'utf8'));
  const {insertionVector}=require('./unit_two_site_search.cjs');
  console.log(JSON.stringify(pairDefectComponent(seeds,Number(t),Number(budget),insertionVector),null,2));
}
if(typeof module!=='undefined')module.exports={pairDefectComponent};
