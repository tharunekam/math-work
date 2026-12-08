"use strict";
const {makePairRing}=require("./verify-composite-lucas-fibers.js");
function lowerExamples(C,graphs){
 const {D,A,f}=makePairRing(C,[23,31]),records=[];
 for(const graph of graphs){
  const j=graph.phase,Z=Array.from({length:D},(_,i)=>f[6*i+j]**2n%C);
  const index=new Map(A.map((x,i)=>[String(x),i]));
  for(const d of [23,31,D]){
   let witness;
   for(const [b,e] of graph.edges){if((b-e)%(D/d)!==0)continue;
    const delta=(Z[b]-Z[e]+C)%C;
    for(let i=0;i<A.length;i++){const k=index.get(String((A[i]+delta)%C));if(k===undefined)continue;
     const s=(A[i]+Z[b])%C,t=(A[k]+Z[e])%C;if(s!==t)throw Error("lower incidence equality");
     const ordinary=i=>6*Math.floor(i/2)+(i%2?4:2);
     witness={free_size:d,fixed_residue:b%(D/d),first:[ordinary(i),6*b+j],second:[ordinary(k),6*e+j],residue:String(s)};break;
    }
    if(witness)break;
   }
   if(!witness)throw Error("no matching pair "+[j,d]);records.push({phase:j,...witness});
  }
 }
 return records;
}
module.exports={lowerExamples};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),C=BigInt(read("composite-2139-source.json").residual),g=read("composite-2139-square-graph.json").graphs;
 if(JSON.stringify(lowerExamples(C,g))!==JSON.stringify(read("composite-2139-sharp-examples.json")))throw Error("sharpness replay");console.log("6 attained upper bounds");}
