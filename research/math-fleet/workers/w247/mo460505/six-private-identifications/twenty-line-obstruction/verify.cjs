'use strict';

function checkTwenty(lines,proof) {
 const key=r=>r.slice().sort((a,b)=>a-b).join(',');
 function table(rows){
  const t=new Int16Array(133*133).fill(-1),seen=new Set();
  for(const r of rows){
   if(r.length!==3||new Set(r).size!==3||r.some(x=>!Number.isInteger(x)||x<0||x>=133)||seen.has(key(r)))throw Error('invalid physical row');seen.add(key(r));
   for(let i=0;i<3;i++){const a=r[i],b=r[(i+1)%3],c=r[(i+2)%3];if(t[133*a+b]!==-1)throw Error('pair reused');t[133*a+b]=t[133*b+a]=c;}
  }return t;
 }
 function hull(t,seed){const v=seed.slice();for(let j=1;j<v.length&&v.length<14;j++)for(let i=0;i<j&&v.length<14;i++){let x=t[133*v[i]+v[j]];if(x>=0&&!v.includes(x))v.push(x);}return v.sort((a,b)=>a-b);}
 const all=table(lines),small=table(proof.lines),keys=new Set(lines.map(key));
 if(proof.lines.length!==20||!proof.lines.every(x=>keys.has(key(x))))throw Error('twenty-line inclusion');
 const P=hull(small,proof.seedP),Q=hull(small,proof.seedQ),common=P.filter(x=>Q.includes(x));
 if(key(P)!==key(proof.P)||key(Q)!==key(proof.Q)||P.length!==13||Q.length!==13||key(common)!=='17,53')throw Error('wrong closure');
 const fullStars=[];for(let a=0;a<133;a++){let degree=0;for(let b=0;b<133;b++)if(all[133*a+b]>=0)degree++;if(degree===132)fullStars.push(a);}
 const counts=Array(15).fill(0);
 for(let a=0;a<133;a++)for(let b=a+1;b<133;b++)for(let c=b+1;c<133;c++)counts[hull(all,[a,b,c]).length]++;
 if(counts[14])throw Error('single seed already overflows');
 return {physicalLines:lines.length,coveredPairs:3*lines.length,fullStars,allTriples:counts.reduce((a,b)=>a+b),singleSeedOverflow:counts[14],minimalRowList:proof.lines.length,firstHull:P,secondHull:Q,intersection:common};
}

const fs=require('node:fs');
const path=require('node:path');
const read=name=>fs.readFileSync(path.join(__dirname,name),'utf8');
const lines=read('ambient-lines.txt').trim().split(/\n/).map(s=>s.trim().split(/\s+/).map(Number));
console.log(JSON.stringify(checkTwenty(lines,JSON.parse(read('twenty.json'))),null,2));
