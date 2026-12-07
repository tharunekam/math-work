"use strict";
const fs=require("node:fs"),path=require("node:path"),{residualModel}=require("./load-residual-model.js");
const {buildProblem,fullOrientationScenarios,allowedLosses}=require("./replay-orientations.js");
const ordinary=require("./mixed-pair-budgets.js"),wide=require("./checked-pair-budgets.js");
function calculateSlice(pack,row,free,loss,k,calculate){
 const {p,U,i}=row,sc=fullOrientationScenarios(U,p,pack.orientation);
 if(free.some(q=>!U.includes(q))||new Set(free).size!==free.length)throw Error("free digit outside support");
 const ids=sc.rows.flatMap((o,a)=>allowedLosses(o,sc,free).includes(loss.join(","))?[a]:[]);
 if(!ids.length)throw Error("ineligible choice");
 const build=j=>buildProblem(pack.data,p,U,free,loss,j,true,true),ref=build(p);
 const sk=x=>JSON.stringify(x.points);for(const j of p?[2,4,5]:[3])if(sk(build(j))!==sk(ref))throw Error("phase regions differ");
 const big=Math.max(ref.grid[0][63],ref.grid[1][63])*256>Number.MAX_SAFE_INTEGER,lib=calculate(big),a=lib.grayBudgetBounds(ref),b=lib.independentBudget(ref,k);
 if(a.N!==b.N||a.survivors[k]!==b.survive||a.endpoints!==b.endpoints)throw Error("exact methods disagree");
 return {i,p,U,free,loss,k,orientations:sc.rows.length,eligible:ids.length,N:a.N,numerator:b.survive,endpoints:a.endpoints,wide:big,survivors:a.survivors};
}
function orientationUnion(pack,results){
 const row=results[0],full=fullOrientationScenarios(row.U,row.p,pack.orientation),union=new Set();
 for(const v of results){const qs=full.qs.map((q,i)=>v.free.includes(q)?-1:i).filter(i=>i>=0);
  if(v.i!==row.i||v.k!==row.k||v.orientations!==full.rows.length||v.loss.length!==qs.length)throw Error("inconsistent orientation");
  const ids=full.rows.flatMap((s,i)=>[0,1].some(h=>qs.every((j,k)=>{const a=s.states[j][h],b=v.loss[k];return a===3?b===1||b===2:a===b;}))?[i]:[]);
  if(ids.length!==v.eligible)throw Error("orientation checks disagree");if(v.numerator>0)for(const i of ids)union.add(i);
 }
 return {i:row.i,total:full.rows.length,covered:union.size,results};
}
if(require.main===module){const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),pack=residualModel(read);
 for(const f of process.argv.slice(2)){const a=read(f);const out=a.results.map(v=>calculateSlice(pack,v,v.free,v.loss,v.k,b=>b?wide:ordinary));if(JSON.stringify(orientationUnion(pack,out))!==JSON.stringify(a))throw Error("orientation replay");console.log(f,a.covered,a.total);}}
