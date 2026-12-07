"use strict";
function run(core,read,L=66){const mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;},A=core.A,n=50;
 const files=JSON.parse(read('conditioned-sources.json')),engine=core.eng,setup=mod(files['conditioned-assignment.js']);
 const lifted={...engine,assemble(n,a,d){const k=engine.assemble(n,a,d);function extend(v){const s=setup.setup({...v,...files},['past','row','left']);
  for(const suf of ['','65']){const name='past-assignment'+suf+'.js';s['baseline-past'+suf+'.js']=s[name];s[name]='const base=require("./baseline-past'+suf+'"),edge=require("./edge-assignment'+suf+'");function table(n,L,g,local=null){const a=base.table(n,L,g,local),b=edge.table(n,L,g,local);if(a.profiles!==b.profiles||a.shifts.join(",")!==b.shifts.join(","))throw Error("price dimensions");return {...a,values:a.values.map((v,i)=>Math.min(v,b.values[i]))};}module.exports={...base,table};';}
  return s;}return {...k,std:extend(k.std),advanced:extend(k.advanced)};}};
 const local=mod(read('inputs/local-tools.js')),fac=mod(read('inputs/solver.js')),row=mod(read('inputs/sorted-row-bounds.js')),geo=mod(read('inputs/physical-overlap.js')).create(n,mod(A.low['calibrate-scale.js']));geo.rows=L=>row.exactRows(n,L,mod(A.low['calibrate-scale.js']));const q=mod(read('inputs/row-cap-specialization.js')).make(n,L,A,core.d,core.p,lifted,fac,local,geo);
 return {one:q,direct:()=>q.M.direct(L,0,true)};
}
module.exports={run};