"use strict";
const {evenLifts}=require("../odd-agreement/even-lifts");
const {product,signRows}=require("../frozen-raw-search");
function enumerate(seed,old,outputs){
  const heads=[], perOutput=[];
  function same(a,b,h){return a.every((w,i)=>w.slice(0,Math.floor(h/(i+1)))===b[i].slice(0,Math.floor(h/(i+1))));}
  for(const [j,o] of outputs.entries()){
    let i=-1,flat=0,closed=0,other=0;
    const counts=evenLifts(seed,67,words=>{
      i++;
      const x=words.slice();x[0]+=seed[0][67];
      const coeff=product(signRows(words,67).map((row,k)=>k===0?[...row,seed[0][67]==="+"?1:-1]:row),68)[68];
      for(let m=0;m<4;m++){
        const a=m&1?-1:1,b=m&2?-1:1;
        if(Math.abs(coeff+a+b)>1)continue;
        flat++;
        const r=x.slice();r[1]+=a===1?"+":"-";r[3]+=b===1?"+":"-";
        if(same(r,old,53)){other++;continue;}
        if(same(r,seed,68)){closed++;continue;}
        heads.push({id:[j,i,m],words:r});
      }
    },Infinity,o.g);
    perOutput.push({output:j,counts,flat,closed,other,retained:flat-closed-other});
  }
  return {heads,perOutput};
}
module.exports={enumerate};
