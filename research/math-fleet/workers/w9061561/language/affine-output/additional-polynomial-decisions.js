// Additional exact searches including the independent hourly worker's quartics.
// Run: node additional-polynomial-decisions.js
"use strict";
const {decideIndices, isqrt} = require("./polynomial-decision.js");

function independentlyCount(s, testSuffix) {
  const scaled=s.map((v,i)=>BigInt(v)*10n**BigInt(i));
  const q=Array(2*s.length-1).fill(0n);
  for(let i=0;i<s.length;i++) {
    q[i]+=scaled[i];
    for(let j=0;j<s.length;j++) q[i+j]+=scaled[i]*scaled[j];
  }
  const words=q.reverse().map(x=>String(x/2n));
  const terminal=words.pop();
  let counts=Array.from({length:10},(_,i)=>i===0?0:1);
  for(const digit of words.join("")) {
    const gap=Number(digit);
    const next=Array(10).fill(0);
    for(let a=0;a<10;a++) for(let b=0;b<10;b++)
      if(Math.abs(a-b)===gap) next[b]+=counts[a];
    counts=next;
  }
  let paths=0, suffixSquares=0;
  for(let first=0;first<10;first++) {
    if(!counts[first]) continue;
    let terms=[[first,0n]];
    for(const digit of terminal) {
      const next=[];
      for(const [a,w] of terms) for(let b=0;b<10;b++)
        if(Math.abs(a-b)===Number(digit)) next.push([b,10n*w+BigInt(b)]);
      terms=next;
    }
    for(const [,word] of terms) {
      paths+=counts[first];
      if(testSuffix) {
        const c=9n+72n*word-8n*BigInt(first)*10n**BigInt(terminal.length);
        if(c>0n&&isqrt(c)**2n===c) suffixSquares+=counts[first];
      }
    }
  }
  return {paths,suffixSquares};
}

function scan(polynomials, suffixAudit=false) {
  let checked=0, paths=0, maximum=0, squareSuffixPaths=0;
  const infinite=[];
  for(const s of polynomials) {
    const decision=decideIndices(s,true);
    const independent=independentlyCount(s,suffixAudit);
    if(Number(decision.paths ?? 0)!==independent.paths)
      throw new Error("path count disagrees for "+s.join(","));
    checked++;paths+=independent.paths;
    maximum=Math.max(maximum,independent.paths);
    if(suffixAudit)squareSuffixPaths+=independent.suffixSquares;
    if(decision.status==="INFINITE") infinite.push({s,decision});
  }
  return {checked,paths,maximum,infinite,...(suffixAudit?{squareSuffixPaths}:{})};
}

function* quartics() {
  for(const high of [3,4,5]) for(let i=0;i<256;i++) {
    let n=i;const s=[];
    for(let j=0;j<4;j++){s.push(n%4);n=Math.floor(n/4);}
    yield [...s,high];
  }
}

function* quintics(constant) {
  for(const high of [4,8,12,20,25,50]) for(let i=0;i<81;i++) {
    let n=i;const s=[constant];
    for(let j=0;j<4;j++){s.push([0,2,5][n%3]);n=Math.floor(n/3);}
    yield [...s,high];
  }
}

const report={quartics:scan(quartics(),true),quintics:[]};
for(const constant of [17,68,736])
  report.quintics.push({constant,...scan(quintics(constant))});
console.log(JSON.stringify(report,null,2));
