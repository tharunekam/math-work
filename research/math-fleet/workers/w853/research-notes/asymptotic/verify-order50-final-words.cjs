"use strict";
const wordFiles=[
  "52/words/0/words-0.json",
  "52/words/1/words-4000.json",
  "52/words/2/words-8000.json",
  "52/words/3/words-12000.json",
  "54/words/0/words-0.json",
  "54/words/1/words-4000.json",
  "56/words/0/words-0.json",
  "58/words/0/words-0.json",
  "60/words/0/words-0.json",
  "62/words/0/words-0.json"
];
function verify(read) {
  const rows=[];
  for(let L=52;L<=64;L+=2){
    const graph=JSON.parse(read(L+"/graph.json"));
    const cover=JSON.parse(read(L+"/cover.json"));
    const seen=new Set();
    for(const file of wordFiles.filter(p=>p.startsWith(L+"/"))){
      for(const word of JSON.parse(read(file))){
        if(word.length%2)throw Error(file+": odd sparse length");
        const f=Array.from({length:50},(_,i)=>i);
        for(let i=0;i<word.length;i+=2){
          const d=word[i],v=word[i+1];
          if(!Number.isInteger(d)||!Number.isInteger(v)||d<1||d>=50||v<1||v>=50||v===d||f[d]!==d)throw Error("sparse permutation");
          f[d]=v;
        }
        if(new Set(f).size!==50||f.reduce((s,v,i)=>s+(v-i)**2,0)!==L)throw Error("bijection or energy");
        const key=f.join(",");
        if(seen.has(key))throw Error("duplicate permutation");
        seen.add(key);
      }
    }
    const planes=cover.planes;
    if(!cover.success||cover.L!==L||graph.n!==50||graph.L!==L||graph.count!==seen.size||cover.leaves!==seen.size||
       planes.reduce((x,row)=>x+row[2],0)!==seen.size)throw Error("coverage counts "+L);
    let min=null;
    if(seen.size){
      min=Math.min(...planes.map(row=>row[3]));
      if(min!==cover.minimumBillionths||BigInt(min)*640000n<=BigInt(L)*1000000000n)throw Error("strict surplus "+L);
    }else if(planes.length!==0)throw Error("nonempty closing support");
    rows.push({L,visits:graph.statistics.reduce((x,c)=>x+c.visits,0),distinct_permutations:seen.size,supports:planes.length,minimum_billionths:min});
  }
  return rows;
}
module.exports={verify};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const prefix=process.argv[2]||path.join(__dirname,"order50-final-energy-panels","shells");
  console.log(JSON.stringify(verify(p=>fs.readFileSync(path.join(prefix,p),"utf8")),null,2));
}
