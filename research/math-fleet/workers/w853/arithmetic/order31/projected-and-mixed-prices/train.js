"use strict";
function train(x, seeds) {
  const out=[];
  for(const v of seeds){
    const F=v.profile.slice(1,8).map((k,i)=>[i+1,k]);
    const r=x.fit(x.fast,x.arb(x.fast),x.as,31,F,35,null);
    if(r.energy || !r.receipt || !r.witness) throw Error("seven-lag original training did not certify a supplied seed");
    const w=r.witness;
    x.arb(x.st).check(w);
    out.push({profile:w.profile,weights:w.weights,mus:[...new Set(["0",w.dual.mu])],F,margin:w.dual.value});
  }
  return out;
}
module.exports={train};
