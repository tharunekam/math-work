import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {verifiedBoards} from "../../../seeded-d4/forbidden/independent.mjs";
const original=readFileSync(new URL("./PackedDegrees.lean",import.meta.url),"utf8");
if(createHash("sha256").update(original).digest("hex")!=="ebc4fcf9faf102415be635fe8c61cf6880fab471ed3d7640b947bca0e4b5e6fe")throw Error("packed table source differs");
const match=original.match(/def byteCount[\s\S]*?\((0x[0-9a-f]+)\s*>>>/i);
if(!match)throw Error("packed table missing");

function auditGraphRows(boards,byteTable) {
  const counts={boards:0, rows:0, degreeBitTests:0, degreeTableLookups:0,
    wholeBoardRows:0, highDegreeVertices:0, saturationComparisons:0, saturated:0,
    candidateLists:0, directSaturationRowDegrees:0, directSaturationBitTests:0,
    packedSaturationLookups:0};
  function slow(row, width) {
    let degree=0;
    for (let index=0;index<width;index++) degree+=(row>>>index)&1;
    return degree;
  }
  function packed(row,width) {
    const low=row&((1<<width)-1);
    const byte=value=>Number((byteTable>>BigInt(4*(value&255)))&15n);
    return byte(low)+byte(low>>>8)+byte(low>>>16);
  }
  for (const entry of boards) {
    const graph=entry.g, width=graph.length;
    if(width>21) throw Error("graph exceeds the registered size");
    counts.boards++;
    const degrees=graph.map(row=>packed(row,width));
    for(let vertex=0;vertex<width;vertex++){
      if(degrees[vertex]!==slow(graph[vertex],width)) throw Error("row degree differs");
      counts.rows++; counts.degreeBitTests+=width; counts.degreeTableLookups+=3;
      if(degrees[vertex]>=4)counts.highDegreeVertices++;
    }
    for(const minimal of [false,true]){
      const high=degrees.reduce((mask,d,v)=>mask|((v<2||(minimal&&d>=4))?1<<v:0),0);
      const fast=graph.map((row,v)=>(v<2&&degrees[v]>=2)||(degrees[v]>=3&&(row&high)!==0));
      const direct=graph.map((row,v)=>{
        const d=slow(row,width);
        return (v<2&&d>=2)||(d>=3&&graph.some((target,u)=>
          ((row>>>u)&1)!==0&&(u<2||(minimal&&slow(target,width)>=4))));
      });
      for(let v=0;v<width;v++){
        if(fast[v]!==direct[v])throw Error("saturation differs");
        counts.saturationComparisons++;counts.saturated+=Number(fast[v]);
      }
      for(let pivot=0;pivot<width;pivot++){
        const original=[],optimized=[];
        function countedDegree(target){
          counts.directSaturationRowDegrees++;
          counts.directSaturationBitTests+=width;
          return slow(graph[target],width);
        }
        if(minimal)counts.packedSaturationLookups+=3*(width-2);
        for(let v=2;v<width;v++)if(v!==pivot&&!(graph[pivot]&(1<<v))){
          const occupied=countedDegree(v)>=3&&graph.some((_,u)=>
             Boolean(graph[v]&(1<<u))&&(u<2||(minimal&&countedDegree(u)>=4)));
          if(!occupied)original.push(v);
          counts.packedSaturationLookups+=3;
          if(!fast[v])optimized.push(v);
        }
        if(original.length!==optimized.length||original.some((v,i)=>v!==optimized[i]))
          throw Error("initial label list differs");
        counts.candidateLists++;
      }
    }
    counts.wholeBoardRows+=width;
  }
  return counts;
}
const result=auditGraphRows(verifiedBoards,BigInt(match[1]));
console.log(JSON.stringify(result,null,2));
