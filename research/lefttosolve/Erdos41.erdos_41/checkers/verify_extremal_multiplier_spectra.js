"use strict";

function check(ok, description) {
  if (!ok) throw new Error(description);
}

function signedLinks(lowerOffsets, parity) {
  const lower = new Set(lowerOffsets);
  const vertices = [];
  for (let u = -5; u <= 6; u++)
    if (u > 0 || lower.has(-u)) vertices.push(u);
  const pairs = [];
  for (let j=0; j<vertices.length; j++)
    for(let i=0; i<j; i++) {
      const x=vertices[i], y=vertices[j], z=x+y;
      if(z>parity || (z%2===0 && lower.has(-z/2))) continue;
      pairs.push([x,y,z]);
    }
  return pairs;
}

function matchingWithDistinctSums(pairs) {
  const sources=new Set(), sums=new Set();
  for(const [x,y,z] of pairs) {
    if(sources.has(x) || sources.has(y) || sums.has(z)) return false;
    sources.add(x); sources.add(y); sums.add(z);
  }
  return true;
}

function rowFromSpectrum(K, lowerOffsets, oddCase=false) {
  const L=Math.floor(K/2);
  const T=new Set(lowerOffsets.map(t=>L-t)), S=new Set();
  if(oddCase) {
    for(let k=1;k<=K;k+=2) S.add(k);
  } else {
    for(const t of T) S.add(t);
    for(let j=L+1;j<=K;j++) if(!T.has(j/2)) S.add(j);
  }
  const list=[...S].sort((a,b)=>a-b), links=[];
  for(let j=0;j<list.length;j++) for(let i=0;i<=j;i++)
    if(S.has(list[i]+list[j])) links.push([list[i],list[j],list[i]+list[j]]);
  check(links.length<=1,"unexpected second Schur relation");
  const scaffold=new Set(links.flat()), blocks=[];
  if(links.length) blocks.push([0,links[0][0],links[0][2]]);
  for(const t of list) if(!scaffold.has(t)) blocks.push([0,t]);
  const B=BigInt(10*K+10);
  const A=blocks.flatMap((block,i)=>block.map(k=>B**BigInt(i+1)+BigInt(k)));
  const triples=new Set(), actual=new Set();
  for(let k=0;k<A.length;k++) {
    for(let j=0;j<k;j++){
      const d=A[k]>A[j]?A[k]-A[j]:A[j]-A[k];
      if(d<=BigInt(K)) actual.add(Number(d));
    }
    for(let j=0;j<=k;j++) for(let i=0;i<=j;i++){
      const v=A[k]+A[j]+A[i];
      check(!triples.has(v),"repeated three-sum in an extremizer");
      triples.add(v);
    }
  }
  check(S.size===Math.ceil(K/2) && actual.size===S.size && [...S].every(x=>actual.has(x)),
        "wrong native spectrum");
  return {K,lowerOffsets,oddCase,sites:A.length,sums:triples.size};
}

function main(){
  const patterns=[],examples=[];
  for(const parity of [0,1]){
    const kept=[];
    for(let mask=0;mask<64;mask++){
      const T=[];
      for(let z=0;z<=5;z++) if(mask>>z&1) T.push(z);
      const links=signedLinks(T,parity);
      if(matchingWithDistinctSums(links)) {
        kept.push(T); examples.push(rowFromSpectrum(40+parity,T));
      }
    }
    patterns.push(kept); examples.push(rowFromSpectrum(40+parity,[],true));
  }
  check(JSON.stringify(patterns)===JSON.stringify([[[],[0],[1],[0,1]],[[],[0]]]),"pattern census");
  return {testedPatterns:128,patterns,examples};
}
const result=main();
if(typeof console!=="undefined") console.log(JSON.stringify(result,null,2));
