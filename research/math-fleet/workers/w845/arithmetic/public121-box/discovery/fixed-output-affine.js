"use strict";
const {product,signRows}=require('./frozen-raw-search');
const {makeWeightedIntervals}=require('./weighted-intervals');
function build(base,stem,B,knownF,knownC,N){
 if(N>=2*(B+1)||knownF<B||knownC<B||base[0].length<knownF)throw Error('non-affine range or short prefix');
 const a=signRows(stem,B);a[0]=signRows(base,knownF)[0];
 const constant=product(a,N),co=a.map((v,k)=>product(a,N-B-1,k));
 const exact=product(signRows(base,knownC),knownC),variables=[];
 if(constant.slice(0,B+1).some((x,n)=>x!==exact[n]))throw Error('incorrect base prefix');
 for(let d=B+1;d<=N;d++)for(let k=1;k<=9;k++)if(d%k===0&&(k!==1||d>knownF))variables.push({k,d});
 const cells=[];for(let n=B+1;n<=N;n++){
  const terms=[];let drift=constant[n];for(let i=0;i<variables.length;i++){const {k,d}=variables[i];if(d>n)break;const w=co[k-1][n-d];if(w){drift+=w;terms.push({literal:i+1,weight:w});}}
  const lo=n<=knownC?exact[n]:-1,hi=n<=knownC?exact[n]:1;
  cells.push({n,terms,lower:Math.ceil((drift-hi)/2),upper:Math.floor((drift-lo)/2)});
 }
 return {B,N,variables,cells,rows:a.map(r=>r.slice(1).map(s=>s===1?'+':'-').join(''))};
}
function solve(Solver,system,order='weight',onBuilt=null){
 const s=new Solver(),vars=system.variables.map(()=>s.new_var()+1);
 const box=makeWeightedIntervals(()=>s.new_var()+1,z=>s.add_clause(z));for(const c of system.cells)box.requireInterval(c.terms,c.lower,c.upper,order);
 const stats={signs:vars.length,...box.statistics()};if(onBuilt)onBuilt(stats);
 const yes=s.solve();let rows=null;
 if(yes){const model=s.get_model();rows=system.rows.slice();for(let i=0;i<vars.length;i++){const {k}=system.variables[i];rows[k-1]+=model[vars[i]-1]===1?'-':'+';}
  const a=product(signRows(rows,system.N),system.N);if(a.some(n=>Math.abs(n)>1))throw Error('replay failed');
 }
 s.delete();return {yes:!!yes,stats,rows};
}
module.exports={build,solve};