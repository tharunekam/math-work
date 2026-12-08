"use strict";
const {affineTemplates,availableRight,blocks,prove}=require("./transfer.cjs");

function population(x){
  x-=x>>>1&0x55555555;
  x=(x&0x33333333)+(x>>>2&0x33333333);
  return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;
}
/** Deterministic calibration of reusable physical inequalities. Only the selected
systems are used by the subsequent exhaustive, individually witnessed census. */
function selectSystems(archive,cap,samples,goal,limit) {
  const systems=affineTemplates(archive,cap), live=availableRight();
  const chunks=Math.ceil(samples.length/32);
  const hit=systems.map(()=>new Uint32Array(chunks));
  let possible=0;
  for(let n=0;n<samples.length;n++){
    const word=samples[n],left=blocks(word),right=blocks(live(word));
    let covered=false;
    for(let i=0;i<systems.length;i++)if(prove(systems[i],left,right,goal)){
      hit[i][n>>>5]|=1<<(n%32);covered=true;
    }
    if(covered)possible++;
  }
  const known=new Uint32Array(chunks),selected=[];
  for(let k=0;k<limit;k++){
    let best=-1,score=0;
    for(let i=0;i<systems.length;i++){
      let count=0;
      for(let b=0;b<chunks;b++)count+=population(hit[i][b]&~known[b]);
      if(count>score){score=count;best=i;}
    }
    if(best<0)break;
    for(let b=0;b<chunks;b++)known[b]|=hit[best][b];
    const system=systems[best];
    selected.push({index:best,word:system.word,path:system.trace,new_sample_cases:score});
  }
  return {original_systems:systems.length,samples:samples.length,any_system:possible,
    selected_system_coverage:selected.reduce((s,x)=>s+x.new_sample_cases,0),selected};
}
module.exports={selectSystems};
