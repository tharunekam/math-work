
"use strict";
// Prior tests refer only to sites strictly below x. The final two sites are fixed.
function emitForwardBans(n,x,hasPrior,mark) {
  if(!Number.isInteger(n)||!Number.isInteger(x)||n<2||x<0||x>=n-2)throw Error("domain");
  const limit=Math.min(Math.floor(x/2),n-3-x);
  for(let d=1;d<=limit;d++)
    if(hasPrior(x-d)&&hasPrior(x-2*d))mark(x+d);
  for(const r of[n-2,n-1]) {
    const gap=r-x;
    if(gap%2)continue;
    const d=gap/2,prior=x-d,q=x+d;
    if(d>0&&prior>=0&&q>x&&q<n-2&&hasPrior(prior))mark(q);
  }
  if(x===n-4)mark(n-3);
}
function forwardBanWords(n,x,priorWords) {
  if(n>96)throw Error("three-word domain");
  const out=new Uint32Array(3);
  emitForwardBans(n,x,p=>((priorWords[p>>>5]>>>(p&31))&1)!==0,
    q=>{out[q>>>5]|=1<<(q&31);});
  return Array.from(out);
}
function physicalAPs(n) {
  const out=[];
  for(let start=0;start<n;start++)for(let d=1;start+3*d<n;d++)
    out.push([start,start+d,start+2*d,start+3*d]);
  return out;
}
function physicalBans(aps,selected) {
  const out=new Set();
  for(const ap of aps) {
    const missing=ap.filter(p=>!selected.has(p));
    if(missing.length===1)out.add(missing[0]);
  }
  return out;
}

function physicalTripleIndex(aps,n) {
 const index=new Map();
 for(const ap of aps)for(let omit=0;omit<4;omit++){
  const t=ap.filter((_,i)=>i!==omit),key=(t[0]*n+t[1])*n+t[2];
  if(!index.has(key))index.set(key,[]);
  index.get(key).push(ap[omit]);
 }
 return index;
}
function bansFromPhysicalTriples(index,n,selected) {
 const sites=[...selected].sort((a,b)=>a-b),out=new Set();
 for(let i=0;i<sites.length;i++)for(let j=i+1;j<sites.length;j++)
  for(let k=j+1;k<sites.length;k++){
   const key=(sites[i]*n+sites[j])*n+sites[k];
   for(const q of index.get(key)||[])if(!selected.has(q))out.add(q);
  }
 return out;
}

function isFree(selected) {
  const a=[...selected].sort((x,y)=>x-y);
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)
    for(let k=j+1;k<a.length;k++)for(let l=k+1;l<a.length;l++)
      if(a[j]-a[i]===a[k]-a[j]&&a[k]-a[j]===a[l]-a[k])return false;
  return true;
}
function verifyWidth(n) {
  const aps=physicalAPs(n),tripleIndex=physicalTripleIndex(aps,n);let xCases=0,fixtures=0,feasible=0,unfeasible=0,witnessBans=0,wordComparisons=0,unionComparisons=0;
  let digest=1469598103934665603n;const mask64=(1n<<64n)-1n;
  for(let x=0;x<n-2;x++) {
    xCases++;
    // Witnesses are generated from literal physical APs, without the update formula.
    const witnesses=[];
    for(const ap of aps)if(ap.includes(x))for(const q of ap)
      if(q>x&&q<n-2) {
        const other=ap.filter(p=>p!==x&&p!==q);
        if(other.every(p=>p<x||p===n-2||p===n-1))witnesses.push({q,other});
      }
    const fixturesForX=[[]];
    for(let a=0;a<x;a++)fixturesForX.push([a]);
    for(let a=0;a<x;a++)for(let b=a+1;b<x;b++)fixturesForX.push([a,b]);
    for(const prior of fixturesForX) {
      const old=new Set(prior.concat([n-2,n-1])),chosen=new Set([...old,x]);
      const legal=isFree(old)&&isFree(chosen);
      if(legal)feasible++;else unfeasible++;
      const expected=new Set(witnesses.filter(w=>w.other.every(p=>old.has(p))).map(w=>w.q));
      const actual=new Set();emitForwardBans(n,x,p=>old.has(p),q=>actual.add(q));
      const key=v=>[...v].sort((a,b)=>a-b).join(",");
      if(key(expected)!==key(actual))throw Error("physical mismatch "+JSON.stringify({n,x,prior,expected:key(expected),actual:key(actual)}));
      const words=new Uint32Array(3);for(const p of prior)words[p>>>5]|=1<<(p&31);
      const banWords=forwardBanWords(n,x,words),wordSites=new Set();
      for(let q=0;q<96;q++)if((banWords[q>>>5]>>>(q&31))&1)wordSites.add(q);
      if(key(wordSites)!==key(actual))throw Error("word adapter mismatch");
      wordComparisons++;fixtures++;witnessBans+=actual.size;
      // The full union check uses physical triples before and after insertion.
      {
        const before=bansFromPhysicalTriples(tripleIndex,n,old),after=bansFromPhysicalTriples(tripleIndex,n,chosen);
        const future=v=>new Set([...v].filter(q=>q>x&&q<n-2));
        const merged=new Set([...future(before),...actual]);
        if(key(merged)!==key(future(after)))throw Error("initial-prefix union mismatch");
        unionComparisons++;
      }
      digest=((digest^BigInt(x+256*prior.length))*1099511628211n)&mask64;
      for(const q of [...actual].sort((a,b)=>a-b))digest=((digest^BigInt(q+1))*1099511628211n)&mask64;
    }
  }
  return{width:n,physicalAPs:aps.length,newSiteCases:xCases,fixtures,feasible,unfeasible,witnessBans,wordComparisons,unionComparisons,digest:digest.toString(),failures:0};
}
function verifyAll() {
 const widths=[...Array.from({length:19},(_,i)=>i+2),94];
 const rows=widths.map(verifyWidth);
 return{method:"Literal physical AP witnesses; all prior subsets of size0,1,2; exact three-word adapter",
  rows,totals:rows.reduce((s,r)=>{for(const k of["fixtures","feasible","unfeasible","witnessBans","wordComparisons","unionComparisons"])s[k]=(s[k]||0)+r[k];return s;},{}),failures:0};
}
if(typeof module!=="undefined") {
 module.exports={emitForwardBans,forwardBanWords,physicalAPs,physicalTripleIndex,bansFromPhysicalTriples,verifyWidth,verifyAll};
 if(require.main===module)console.log(JSON.stringify(verifyAll(),null,2));
}
