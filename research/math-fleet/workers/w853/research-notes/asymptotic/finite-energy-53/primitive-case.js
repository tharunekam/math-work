"use strict";
function get(L,lo,hi){
 const base=require("./primitive-assignment").bounds(require("./primitive-price-"+L+".json"),lo,hi);
 const data=require("./primitive-condition-"+L+".json"),choices=data.local.failures.filter(c=>c.rawMinimum<=hi);if(!choices.length)return {...base,empty:true,reason:"local"};
 const gm=Math.max(...choices.map(c=>c.gainMinimum))+1;
 for(const row of data.joint){const c=require("./primitive-conditional").bounds(row,lo,hi,gm);
  if(c.empty)return {...c,gm,reason:"price"};if(c.b2[0]*base.b2[1]<base.b2[0]*c.b2[1])base.b2=c.b2;
  for(let i=0;i<2;i++)base.gains[i]=Math.max(base.gains[i],c.gains[i]);}
 return {...base,gm};
}
module.exports={get};
