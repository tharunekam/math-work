"use strict";
const {signRows,product}=require("./frozen-raw-search");
const {passes}=require("./affine-preflight");
const {countAffine}=require("./memo-count-affine");
const {exactBridge}=require("./bounded-affine");

// Count fixed-output prefixes through 50 by conditioning on their unique
// raw-25 prefix. Fixed output through 41 is necessary for each such prefix.
function count50(seed,donor,cap=4000) {
  const fixed=product(signRows(seed,50),50),fixed41=fixed.slice(0,42);
  let survivors=0,completed=0,partial=0,visits=0;
  const unresolved=[];
  const stage=exactBridge(donor.w,20,fixed41,25,100000,(w25,id)=>{
    if(!passes(w25,25,fixed))return;
    ++survivors;
    const r=countAffine(w25,25,fixed,cap);
    visits+=r.visits;
    if(r.complete)completed+=r.count;
    else {partial+=r.count;unresolved.push([id,r.count]);}
  });
  if(!stage.complete)throw Error("raw-25 generation incomplete");
  return {donor:[donor.i,donor.j],raw25:stage.leaves,survivors,completed,partial,visits,unresolved};
}
module.exports={count50};
