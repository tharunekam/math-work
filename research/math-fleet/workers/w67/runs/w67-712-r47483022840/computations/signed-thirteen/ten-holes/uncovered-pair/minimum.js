"use strict";
const cohorts=[
 ["E72-H3","bb7f51a210e095317d9899d219eadc25696de164",72,{"1":232,"2":695,"3":527}],
 ["E73-H4","e81ccb30deb4a968c7ce35fda9dc17b2d4cd107d",73,{"2":607,"3":530}],
 ["E74-H4","e01a83823a77a0f05bd6ef8e1231c127af2a12a0",74,{"2":50,"3":136}],
 ["E75","7b85215501d3a7a58450c13f367cfbc8c0fd06d9",75,{"3":20}]
];
function minimumPairHistogram(wordText,edgeCount){
 const words=wordText.trim().split(/\s+/), counts={};
 if(new Set(words).size!==words.length)throw Error("duplicate word");
 for(const word of words){
  if(!/^[01]{120}$/.test(word))throw Error("malformed ten-point incidence");
  const pairs=Array.from({length:10},()=>new Uint8Array(10));let at=0,ordinary=0;
  const triples=new Set();
  for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++)if(word[at++]==="1"){
   ordinary++;pairs[i][j]++;pairs[i][k]++;pairs[j][k]++;triples.add(1<<i|1<<j|1<<k);
  }
  if(ordinary!==edgeCount)throw Error("incorrect edge count");
  for(let i=0;i<10;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let l=0;l<k;l++){
   const set=1<<i|1<<j|1<<k|1<<l;if([i,j,k,l].every(x=>triples.has(set^(1<<x))))throw Error("ordinary tetrahedron");
  }
  let smallest=10;for(let i=0;i<10;i++)for(let j=0;j<i;j++)smallest=Math.min(smallest,pairs[j][i]);
  counts[smallest]=(counts[smallest]||0)+1;
 }
 return counts;
}
function verifyDirectory(readWord,sha){
 const out={};
 for(const [filename,oid,edges,expected] of cohorts){
  const input=readWord(filename);if(sha(input)!==oid)throw Error("wrong input blob "+filename);
  const counts=minimumPairHistogram(input,edges);
  if(JSON.stringify(counts)!==JSON.stringify(expected))throw Error("incorrect histogram "+filename);
  out[filename]={oid,histogram:counts};
 }
 return out;
}
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
 const result=verifyDirectory(name=>fs.readFileSync(path.join(__dirname,name+".txt"),"utf8"),input=>
  crypto.createHash("sha1").update("blob "+Buffer.byteLength(input)+"\0"+input).digest("hex"));
 console.log(JSON.stringify(result,null,2));
}
module.exports={minimumPairHistogram,verifyDirectory};