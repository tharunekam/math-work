'use strict';
const {grade}=require('./saturated-observers.js');
const {enumerate,physical}=require('./four-colors.js'),{exactPattern,coordinate}=require('./five-frames.js'),{canonical}=require('./five-banks.js');
function fixed(colors){
 const q=enumerate(colors).out.filter(r=>r.n===colors&&r.b.length===5&&physical(r)&&exactPattern(r,r.b));
 const reps=[...new Map(q.map(r=>[canonical(coordinate(r.b)),r])).values()];
 return {oriented:q.length,results:reps.map((r,id)=>grade({id,colors,p:[0,1],q:r.b.map((x,j)=>[-x[5]+'/'+x[j],'0'])}))};
}
function lines(rows,colors){return [...new Map(rows.map(r=>[r.id+'/'+r.p.join(),r])).values()].map(s=>grade({...s,colors}));}
module.exports={fixed,lines};if(require.main===module){const mode=process.argv[2]||'fixed',k=Number(process.argv[3]||7);console.log(JSON.stringify(mode==='fixed'?fixed(k):lines(require(process.argv[4]),k)));}
