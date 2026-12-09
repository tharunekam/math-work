"use strict";
function multiplierCover(B, limit) {
  const M=B.reduce((a,p)=>a*p,1);
  const unary=[];
  for(let u=0;u<M;u++) if(B.every(p=>u%p!==0)) unary.push(u);
  const candidates=[];
  for(let j=1;j<=limit;j++){
    const covered=[];
    for(const u of unary){
      const v=u*j%M;
      if(v*(v-1)%M===0)covered.push(u);
    }
    if(covered.length)candidates.push({j,covered});
  }
  const remain=new Set(unary);const chosen=[];
  while(remain.size){
    let largest=0,win=null;
    for(const c of candidates){
      let count=0;for(const u of c.covered)if(remain.has(u))count++;
      if(count>largest){largest=count;win=c;}
    }
    if(!win)throw Error('incomplete');
    chosen.push(win.j);for(const u of win.covered)remain.delete(u);
  }
  for(let i=chosen.length-1;i>=0;i--){
    const other=chosen.filter((j,h)=>h!==i);
    if(unary.every(u=>other.some(j=>{let v=u*j%M;return v*(v-1)%M===0})))chosen.splice(i,1);
  }
  const missing=[];
  for(let u=0;u<M;u++){
    if(!chosen.some(j=>{const v=u*j%M;return v*(v-1)%M===0}))missing.push(u);
  }
  if(missing.length)throw Error('nonunits missing');
  return {B,M,limit,units:unary.length,chosen};
}
const cases=[[[3],2],[[3,5],7],[[3,5,7],34],[[3,5,7,11],293],[[3,5,7,11,13],2974]];
for(const [primes, maximum] of cases)console.log(JSON.stringify(multiplierCover(primes, maximum)));
