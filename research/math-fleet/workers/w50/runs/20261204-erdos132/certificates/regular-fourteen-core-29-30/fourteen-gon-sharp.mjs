import {realCyclotomic} from "./polygon-shared.mjs";
import {readFileSync} from "node:fs";

export function replay(f, report) {
  const O=report.old, same=(a,b)=>a.toString()===b.toString();
  const sq=a=>f.mul(a,a), fano=[[1,2,3],[1,4,5],[2,4,6],[3,5,6],[3,4,7],[2,5,7],[1,6,7]];
  const ratios=new Map();
  for(let i=0;i<7;i++)for(let j=0;j<7;j++)if(i!==j){
    const key=JSON.stringify(f.quotient(O[i],O[j]));
    if(ratios.has(key))throw Error("repeated ratio");
    ratios.set(key,{x:O[i],z:O[j],i:i+1,j:j+1});
  }
  for(const {projectiveScalar:b} of report.cases[0].witnesses) {
    const key=JSON.stringify(f.quotient(sq(b.p),[b.d*b.d]));
    if(!ratios.has(key))throw Error("two-hit radius outside ratio list");
  }
  const delta=(i,j)=>Math.min(Math.abs(i-j),14-Math.abs(i-j));
  const offsets=s=>new Set(s.flatMap((x,i)=>s.slice(i+1).map(y=>delta(x,y))));
  let quartets=0;
  const masks=new Set();
  for(let i=0;i<14;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let l=0;l<k;l++){
    const M=offsets([i,j,k,l]);
    if(!fano.some(T=>T.every(d=>M.has(d))))throw Error("quartet misses every Fano line");
    masks.add([...M].sort((a,b)=>a-b).join(","));
    quartets++;
  }
  const sqBank={
    vertex:report.vertexCoefficients.map(sq),
    edge:report.edgeDividedCoefficients.map(c=>f.mul(report.edgeCommonCoefficientSquared,sq(c)))};
  function count({x,z},phase,offsets,center=false) {
    const base=new Map();
    const put=v=>base.set(v.toString(),v);
    for(const l of O)put(f.mul(z,l));
    for(const i of offsets)put(f.mul(x,O[i-1]));
    if(center){put(x);put(z)}
    let overlap=0;
    for(const v of base.values()){
      const left=sq(f.sub(f.add(z,x),v));
      if(sqBank[phase].some(c=>same(left,f.mul(f.mul(x,z),c))))overlap++;
    }
    return (phase==="edge"?7:8)+base.size-overlap;
  }
  let trials=0, minimum=Infinity;
  const histogram={};
  for(const r of ratios.values())for(const phase of ["vertex","edge"])for(const T of fano) {
    const D=count(r,phase,T);
    if(D<15)throw Error("four outsiders at distance cap fourteen");
    trials++;
    minimum=Math.min(minimum,D);
    histogram[D]=(histogram[D]??0)+1;
  }
  const r={x:O[1],z:O[3]}, ids=[0,4,9];
  const realized=count(r,"vertex",offsets(ids),true);
  if(realized!==14)throw Error("sharp example does not realize fourteen distances");
  return {quartets,differentOffsetPatterns:masks.size,minimalOffsets:fano,
    doubleHitVertexScalars:report.cases[0].witnesses.length,nonidentityRadii:ratios.size,
    quartetsAtRatios:trials,minimumDistances:minimum,histogram,
    sharpExample:{squaredRadius:"L2/L4",phase:"vertex",sites:ids,center:true,totalSites:18,realized}};
}

const report=JSON.parse(readFileSync(new URL("./two-old-hits.json",import.meta.url),"utf8"));
console.log(JSON.stringify(replay(realCyclotomic(7),report),null,2));
