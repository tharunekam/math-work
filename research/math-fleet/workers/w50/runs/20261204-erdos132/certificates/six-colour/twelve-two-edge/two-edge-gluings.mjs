import fs from 'node:fs';
import {createHash} from 'node:crypto';
function collectExtensions(dataset, n, removeCount) {
  const banks=new Map();
  function slot(i,j) {if(i>j) [i,j]=[j,i];return j*(j-1)/2+i;}
  function combinations(n,k,at=0,old=[],out=[]) {
    if(old.length===k){out.push(old.slice());return out;}
    for(let i=at;i<=n-k+old.length;i++){old.push(i);combinations(n,k,i+1,old,out);old.pop();}
    return out;
  }
  for(const [tag,charts] of Object.entries(dataset.cards[n]))for(const [sig,word] of charts){
    const E=[...word].map(Number);
    for(const omitted of combinations(sig.length,removeCount)){
      const keep=sig.map((_,i)=>i).filter(i=>!omitted.includes(i));
      const baseSig=keep.map(i=>sig[i]),baseEdge=[];
      for(let j=1;j<keep.length;j++)for(let i=0;i<j;i++)baseEdge.push(E[slot(keep[i],keep[j])]);
      const id=tag+"|"+baseSig.join(",")+"|"+baseEdge.join("");
      if(!banks.has(id)){
        const hist=[0,0,0,0,0];
        for(const ch of tag)hist[+ch]++;
        for(const v of baseSig)for(let j=0;j<4;j++)hist[Math.floor(v/5**j)%5]++;
        for(const ch of baseEdge)hist[ch]++;
        banks.set(id,{hist,ext:new Map()});
      }
      const profiles=omitted.map(i=>{
        const p=[];
        for(let s=3;s>=0;s--)p.push(Math.floor(sig[i]/(5**s))%5);
        for(const j of keep)p.push(E[slot(i,j)]);
        return p.join("");
      });
      const inner=[];
      for(let j=1;j<omitted.length;j++)for(let i=0;i<j;i++)inner.push(E[slot(omitted[i],omitted[j])]);
      const key=profiles.join(":")+"|"+inner.join("");
      banks.get(id).ext.set(key,{profiles,inner});
    }
  }
  return banks;
}
function starJoins(dataset, spokes){
  const leafBanks=collectExtensions(dataset,11,spokes);
  const centerBanks=collectExtensions(dataset,12-spokes,1);
  const summary={spokes,compatibleCores:0,potential:0,equalProfiles:0,remaining:0,rare:{},spectra:{}};
  const failures=[],records=[];
  for(const [id,leaves] of leafBanks){
    const centers=centerBanks.get(id);
    if(!centers) continue;
    summary.compatibleCores++;
    for(const P of leaves.ext.values())for(const Q of centers.ext.values()){
      summary.potential++;
      if(P.profiles.includes(Q.profiles[0])){summary.equalProfiles++;continue;}
      const hist=[...leaves.hist,spokes];
      for(const profile of [...P.profiles,...Q.profiles])for(const ch of profile)hist[+ch]++;
      for(const c of P.inner)hist[c]++;
      if(hist.reduce((a,b)=>a+b)!==66)throw Error('Invalid twelve-site gluing');
      const s=hist.slice().sort((a,b)=>a-b),rare=s.filter(x=>x>0&&x<=12).length;
      summary.remaining++;summary.rare[rare]=(summary.rare[rare]||0)+1;
      summary.spectra[s.join(",")]=(summary.spectra[s.join(",")]||0)+1;
      if(rare<3)failures.push({id,P,Q,hist});
      records.push([id,P.profiles,P.inner,Q.profiles[0],s]);
    }
  }
  return {summary,failures,records};
}
function matchingCycles(banks) {
  const sum={cores:banks.size,profilePairs:0,choicesOfDiagonalMatching:0,remaining:0,rare:{},spectra:{}};
  const failures=[],records=[];
  for(const [id,base] of banks){
    const edge=new Map(),profiles=new Set();
    const key=(x,y)=>x<y?x+":"+y:y+":"+x;
    for(const {profiles:[x,y],inner:[c]} of base.ext.values()){
      if(x===y)continue;
      profiles.add(x);profiles.add(y);const k=key(x,y);
      if(!edge.has(k))edge.set(k,new Set());edge.get(k).add(c);
    }
    sum.profilePairs+=edge.size;
    const vs=[...profiles].sort();
    for(let i=0;i<vs.length;i++)for(let j=i+1;j<vs.length;j++)
      for(let k=j+1;k<vs.length;k++)for(let l=k+1;l<vs.length;l++){
        const V=[vs[i],vs[j],vs[k],vs[l]];
        for(const ord of [[0,1,2,3],[0,2,1,3],[0,1,3,2]]){
          const E=ord.map((v,t)=>edge.get(key(V[v],V[ord[(t+1)%4]])));
          if(E.some(s=>!s))continue;
          sum.choicesOfDiagonalMatching++;
          for(const a of E[0])for(const b of E[1])for(const c of E[2])for(const d of E[3]){
            const hist=[...base.hist,2];
            for(const prof of V)for(const z of prof)hist[+z]++;
            for(const z of [a,b,c,d])hist[z]++;
            if(hist.reduce((x,y)=>x+y)!==66)throw Error('wrong matching edge count');
            const s=hist.slice().sort((x,y)=>x-y),rare=s.filter(z=>z>0&&z<=12).length;
            sum.remaining++;sum.rare[rare]=(sum.rare[rare]||0)+1;
            sum.spectra[s.join(",")]=(sum.spectra[s.join(",")]||0)+1;
            if(rare<3)failures.push({id,V,ord,edges:[a,b,c,d],hist});
            records.push([id,ord.map(i=>V[i]),[a,b,c,d],s]);
          }
        }
      }
  }
  return {summary:sum,failures,records};
}
function anchorCoverage(models,deletions) {
 const slot=(n,i,j)=>i>j?slot(n,j,i):i*(2*n-i-1)/2+j-i-1;
 function choose(ns,k){if(k===0)return [[]];let out=[];ns.forEach((v,i)=>{for(const rest of choose(ns.slice(i+1),k-1))out.push([v,...rest]);});return out;}
 const hist={},bad=[];
 for(const [id,w] of models){
  const n=(1+Math.sqrt(1+8*w.length))/2;const V=Array.from({length:n},(_,i)=>i);
  const anchors=new Map();
  for(const a of V)for(const b of V)if(b!==a)for(const c of V)if(c!==a&&c!==b)
    for(const e of V)if(e!==a&&e!==b&&e!==c){
      const four=[a,b,c,e],labels=new Map();let pattern="";
      for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
        const x=w[slot(n,four[i],four[j])];if(!labels.has(x))labels.set(x,labels.size);
        pattern+=String(labels.get(x));
      }
      if(pattern==="012323"||pattern==="012324")anchors.set(four.slice().sort((u,v)=>u-v).join(","),four);
    }
  for(const del of choose(V,deletions)){
    const surviving=[...anchors.values()].filter(a=>a.every(v=>!del.includes(v))).length;
    hist[surviving]=(hist[surviving]||0)+1;
    if(!surviving)bad.push([id,del]);
  }
 }
 return {deletions,hist,bad};
}
function nonanchoredBases(models, exceptional){
 const edge=(w,i,j)=>w[i<j?i*(19-i)/2+j-i-1:j*(19-j)/2+i-j-1];
 function eachPerm(input,fn){let a=input.slice();
  function rec(k){if(k===a.length){fn(a);return;}for(let i=k;i<a.length;i++){
    [a[k],a[i]]=[a[i],a[k]];rec(k+1);[a[k],a[i]]=[a[i],a[k]];
  }}rec(0);
 }
 const ws=new Map(models),bases=new Map(),reports=[];
 for(const [id,om] of exceptional){
  const w=ws.get(id);const keep=Array.from({length:10},(_,i)=>i).filter(i=>!om.includes(i));
  let best=null,frames=[];
  eachPerm(keep,vs=>{
    const pal=[],encode=x=>{if(!pal.includes(x))pal.push(x);return pal.indexOf(x)};
    let fixed='';
    for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)fixed+=encode(edge(w,vs[i],vs[j]));
    if(best===null||fixed<best){best=fixed;frames=[];}
    if(fixed===best)frames.push([vs.slice(),pal]);
  });
  const tag="no-anchor|"+best;
  if(!bases.has(tag)){
    const hist=[0,0,0,0,0];
    for(const z of best)hist[+z]++;bases.set(tag,{hist,ext:new Map()});
  }
  for(const [vs,pal] of frames){
    const missing=[0,1,2,3,4].filter(x=>!pal.includes(x));
    eachPerm(missing,free=>{
      const all=pal.concat(free);
      const sig=om.map(t=>vs.map(v=>all.indexOf(edge(w,t,v))).join("")).sort();
      const inner=[all.indexOf(edge(w,...om))];
      bases.get(tag).ext.set(sig.join(':')+'|'+inner[0],{profiles:sig,inner});
    });
  }
  reports.push([id,om,best,frames.length,frames[0][1].length]);
 }
 return {bases,reports};
}

const inputs=process.argv.slice(2,4).map(p=>fs.readFileSync(p));
const hashes=inputs.map(v=>createHash('sha256').update(v).digest('hex'));
if(hashes[0]!=='12fce913b52779c5ce843586ebb4b8e3d138ce76efd13f6a37f35b9c83fe666c'||hashes[1]!=='309b186be8fb24ac7ba66cc6f0e8db08192e23bf301377fb23dc53f79500ae61')throw Error('Input checksum');
const [deck,words]=inputs.map(v=>JSON.parse(v));
const S=starJoins(deck,2), M=matchingCycles(collectExtensions(deck,10,2));
const {bad}=anchorCoverage(words[10],2), extra=nonanchoredBases(words[10],bad), E=matchingCycles(extra.bases);
if(S.failures.length+M.failures.length+E.failures.length)throw Error('fewer than three rare distances');
console.log(JSON.stringify({star:S.summary,matching:M.summary,anchorFree:E.summary,anchorFreeFrames:extra.reports},null,2));
