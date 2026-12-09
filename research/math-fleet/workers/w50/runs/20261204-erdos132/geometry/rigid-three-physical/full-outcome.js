'use strict';
const {grade}=require('./small-tails.js');
function audit(models,frames){
 const gcd=(a,b)=>b?gcd(b,a%b):a,covered=grade(frames,models);
 if(covered.some(r=>r.unresolved))throw Error('open physical embeddings');
 const reps=covered.map(z=>z.model),transfers=[];
 for(const [j,d] of models.slice(0,10).entries()){
  if(reps.includes(j))continue;
  let hit;
  for(const i of reps){const q=models[i],h=d.torsion;if(q.torsion!==h)continue;
   for(let k=1;k<h&&!hit;k++)if(gcd(k,h)===1)for(let t=0;t<h&&!hit;t++){
    const a=q.pins.map(z=>(z[1]*k+t)%h).sort((a,b)=>a-b);
    const b=d.pins.map(z=>z[1]).sort((a,b)=>a-b);
    if(a.join()===b.join())hit={model:j,representative:i,unitPower:k,rotation:t,order:h};
   }
  }
  if(!hit)throw Error('uncovered rigid frame '+j);
  transfers.push(hit);
 }
 return {direct:covered,transfers,signedBindings:covered.reduce((n,r)=>n+r.signedPhysical,0),
   intervalTails:covered.reduce((n,r)=>n+r.intervalTails,0),unresolved:0};
}
module.exports={audit};
if(require.main===module){
 const fs=require('node:fs'),read=f=>JSON.parse(fs.readFileSync(f)),models=read('../center-four-rim/low-angular-models.json');
 console.log(JSON.stringify(audit(models,[0,1,2,3,4,5,6,7].map(m=>read('frame-'+m+'.json'))),null,2));
}
