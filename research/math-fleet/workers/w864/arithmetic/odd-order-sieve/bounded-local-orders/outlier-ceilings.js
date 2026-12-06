"use strict";
const tables={...require("../../inverse-700/components.json"),...require("../../inverse-700-completion/components.json")};
function summary(B){
 let C=1n,count=0;const orders=new Set();
 for(let e=1;e<=B;e+=2){if(e%3===0)continue;for(const p of tables[e].map(BigInt)){
   if(p%24n===1n&&BigInt(e)%p!==0n){C*=p;count++;orders.add(e);}
 }}
 return {B,eligibleFactors:count,orders:orders.size,eligibleProduct:String(C),largestPossibleOutlierOrder:String(2n*C-1n)};
}
module.exports={summary};
if(require.main===module)console.log(JSON.stringify([13,19,49,100,160,180,200,220,300,700].map(summary),null,2));
