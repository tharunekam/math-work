"use strict";
const path=require("path");
function one(n,ref,req){const {approximate,grams}=req("cutoff-350-calibration"),{natLower}=req("cutoff-350-small");const C=1000001n,D=1000000n,en=(C*C-D*D)*100000001n,ed=D*D*100000000n;const gr=grams(approximate(n));const lower=gr.map(([p,q],i)=>Number(100000n*(p*ed-BigInt(2*i+2)*en*q)/(q*ed)));const upper=gr.map(([p,q],i)=>Number((100000n*(p*ed+BigInt(2*i+2)*en*q)+q*ed-1n)/(q*ed)));const h=Math.max(...[14,16,18,20,22,24].map(k=>{const [a,b]=natLower(n,k,upper[0],0);return Number(100n*a/b)}));
const site=req("natural-cubic-geometry").dimension(n);const moments=req("natural-entry-moments").verify(n,n);const stats={fourthTraceUpperUnits:upper[1],secondTraceUnits:upper[0],secondTraceLowerUnits:lower[0],entryUnits:site.entryUnits,rowUpperUnits:site.rowUpperUnits,rowLowerUnits:site.rowLowerUnits,permanentLowerHundredths:h,site,tagged:true};const a=req("natural-omitted-signed-cubic").dimension(n,ref.cutoff,stats);const b=undefined;return {n,cutoff:ref.cutoff,upper,lower,h,entry:moments.upperBillionths,a,b,ref};}
function verify(directory){
 const req=id=>require(path.join(directory,id));
 const refs=[...req("natural-omitted-tagged-100-124.json").rows,...req("natural-omitted-tagged-125-169.json").rows];
 const out=[];
 for(const ref of refs.filter(x=>x.order>=120)){
  const z=one(ref.order,ref,req);if(JSON.stringify(z.a)!==JSON.stringify(ref))throw Error("record mismatch "+z.n);
  out.push({order:z.n,traceLower:z.lower,traceUpper:z.upper,naturalFloorHundredths:z.h,entryMomentUpperBillionths:z.entry,...z.a});
 }
 if(out.length!==50||out.some((r,i)=>r.order!==120+i))throw Error("orders");
 return {orders:[120,169],originalTupleEquality:true,rows:out};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(path.resolve(process.argv[2])),null,2));
