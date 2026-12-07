"use strict";
function kernel(api,prices,referenceBanks) {
 const n=32,N=31,cap=184,P=api.get("./natural-normalized-21-169.json").rows.find(w=>w.order===n).permanent;
 const raw=api.get("./natural-occupancy-21-36.json").find(w=>w.n===n);
 const refs=[{inner:[0],permanent:raw.naturalPermanent,weights:["0",...raw.occupancyNumerators]},...referenceBanks];
 const log=api.get("./tangent").logBounds;
 const oracle=refs.map(r=>{const c=prices.scores(n,r,P,log);return prices.energyOracle(n,cap,c.prices,c.intercept);});
 function seek(pre){
  for(let j=0;j<oracle.length;j++){const v=oracle[j].lower(pre);if(!Number.isFinite(v))return null;
   if(v>0)return {budgetReference:j,budgetScore:v};}
  return null;
 }
 function check(p){
  const extra=p.cuts.filter(c=>c.budgetReference!==undefined),rest=p.cuts.filter(c=>c.budgetReference===undefined);
  const r=api.check({...p,cuts:rest,open:p.open.concat(extra.map(x=>x.prefix))});let gain=0n;
  for(const c of extra){
   if(!Number.isInteger(c.budgetReference)||!oracle[c.budgetReference]||!Number.isSafeInteger(c.budgetScore)||c.budgetScore<=0||oracle[c.budgetReference].lower(c.prefix)!==c.budgetScore)throw Error("budget-price certificate");
   let f=1n;for(let k=2;k<=N-c.prefix.length;k++)f*=BigInt(k);gain+=f;
  }
  return {...r,strict:String(BigInt(r.strict)+gain),open:String(BigInt(r.open)-gain),budgetLeaves:extra.length,budgetStrict:String(gain)};
 }
 return {seek,check,states:()=>oracle.map(q=>q.states())};
}
function generator(stock,fast,source,k){
 const before="if(occ&&prefix.length>=fixedPrefix.length)";
 const after="if(prefix.length>=fixedPrefix.length){const z=require('./fixed-budget').seek(prefix);if(z){cuts.push({prefix:prefix.slice(),...z});return;}}\n   "+before;
 const code=source.replace(before,after).replace("c.natural||c.anchor||c.energy?c:","c.natural||c.anchor||c.energy||c.budgetReference!==undefined?c:");
 if(code===source||!code.includes("||c.budgetReference!==undefined?c:"))throw Error("search hook");
 const m={exports:{}};Function("module","require",code)(m,id=>id==="./fixed-budget"?k:fast.get(id));
 return (prefix,limit)=>m.exports.search(32,prefix[0],limit,31,prefix,stock.energy);
}
module.exports={kernel,generator};
