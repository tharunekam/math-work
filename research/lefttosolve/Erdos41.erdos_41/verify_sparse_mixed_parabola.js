"use strict";
function audit(levels){
  const red=[0n],blue=[1n];
  for(let j=0;j<levels;j++){red.push(16n*7n**BigInt(j));blue.push(24n*7n**BigInt(j)+1n);}
  const row=red.concat(blue), triples=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const s=row[i]+row[j]+row[k];if(triples.has(s))throw Error("triple collision");triples.add(s);
  }
  const anchor=-1,seen=new Map(),comp=new Set();let bothSquarefree=0;
  const key=(u,v)=>[u.join("."),v.join(".")].sort().join(" = ");
  for(let a=0;a<red.length;a++)for(let b=a;b<red.length;b++)
  for(let c=0;c<blue.length;c++)for(let d=c;d<blue.length;d++){
    const s=red[a]+red[b]+blue[c]+blue[d],q=[a-1,b-1,c-1,d-1];
    for(const old of seen.get(s)||[]){comp.add(key(old,q));if(a!==b&&c!==d&&old[0]!==old[1]&&old[2]!==old[3])bothSquarefree++;}
    const f=seen.get(s)||[];f.push(q);seen.set(s,f);
  }
  const expect=new Set();
  for(let j=0;j+1<levels;j++)expect.add(key([j,j,j,j+1],[j+1,j+1,anchor,anchor]));
  for(let j=0;j+2<levels;j++)expect.add(key([j,j,j,j+2],[j+1,j+2,j+1,j+1]));
  if(expect.size!==comp.size||[...expect].some(k=>!comp.has(k)))throw Error("mixed classification");
  return {levels,sites:row.length,largestSite:String(blue.at(-1)),tripleSums:triples.size,
    mixedLabels:seen.size,genuineMixedComparisons:comp.size,comparisonsWithBothWordsSquarefree:bothSquarefree};
}
if(typeof require!=="undefined"&&require.main===module)
  console.log(JSON.stringify([3,7,15,30].map(audit),null,2));
