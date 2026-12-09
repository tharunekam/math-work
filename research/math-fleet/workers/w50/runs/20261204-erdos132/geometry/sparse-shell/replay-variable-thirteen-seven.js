'use strict';
const {check}=require('./eight-core-sparsity.js'),{grade}=require('./eight-core-completions.js');
function replay(patterns,chart){
 const w=patterns[chart.i],out={i:chart.i,generic:chart.generic,factors:chart.factors.length,physical:chart.values.length,pre:{},extensions:{},observers:0,survivors:[]};
 for(const [j,sol] of chart.values.entries()){const r=check(w,sol);out.pre[r.kind]=(out.pre[r.kind]||0)+1;if(r.kind!=='open')continue;
  const v=grade(w,sol,13,7);out.observers+=v.bank;for(const [k,n] of Object.entries(v.reason))out.extensions[k]=(out.extensions[k]||0)+n;
  for(const p of v.out)out.survivors.push({j,...p});
 }return out;
}
module.exports={replay};if(require.main===module){const fs=require('fs'),[patterns,...files]=process.argv.slice(2),P=JSON.parse(fs.readFileSync(patterns)).patterns;
 for(const f of files)console.log(JSON.stringify(replay(P,JSON.parse(fs.readFileSync(f)))));}
