"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-two-sector-trial");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-110-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const angular=require("./centered-esp-angular");
const normalized=require("../../arithmetic/natural-normalized-21-169.json");
const gram=require("./raw-prefix-gram"), rawMom=require("./natural-raw-assignment");
const {verify:checkLags}=require("./signed-natural-lags");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-110-small");
const medium=require("./cutoff-110-medium"), capacity=require("./cutoff-110-capacity");
function verifyKernels(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=110,U=119;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(235n**2n*1000n + 256000000n >= 311200000n,"natural even sector");
 check(BigInt(f.worst.upper)<=366426376n && BigInt(o.worst.upper)<=195606235n && BigInt(e.worst.upper)<=173033569n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,45),md=shape.verify(profile,N,150);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=266088590n && BigInt(md.minimumRawOverlap)>=171611046n && BigInt(md.maximumRawEntry)<=3454057939n,"perturbed geometry");
 const duals=[[35,97,101],[55,96,102],[85,95,103],[120,92,104],[140,92,104],[140,93,103],[150,90,106]].map(t=>dual(N,U,...t));
 const table=transport(N,U);
 for(const n of Array.from({length:U-N+1},(_,i)=>N+i)){const a=normalized.rows.find(x=>x.order===n);check(a&&a.units==="1000000000000"&&BigInt(a.normalizedLower)>=1191000000000n&&BigInt(a.normalizedUpper)<=1192100000000n,"exact natural permanent "+n);}
 const halves=small.verify();
 const coeff=angular.verify(N,U);check(coeff.worstMillionths<=2483000,"complex centered coefficient bound");
 const lags=checkLags(N,U);
 const raw=rawAbel(N,U),trial=eigen(N,U),prefixGram=gram.verify(N,U),rawTiers=[];
 for(const [cap,bound] of [[145,445],[180,465],[350,540],[480,620]]){const t=rawMom.verify(N,U,cap,100,100);check(t.upper[0]<=bound,"fixed natural row moment "+cap);rawTiers.push(t);}
 return {prefixGram,rawTiers,rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,angular:coeff,signedNaturalLags:lags,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals),capacity:capacity.verify(profile,shape)};
}
function checkFirstLags(records,summary,build){
 const rows=Array.isArray(records)?records:records.rows;
 const values=[];for(let n=110;n<=119;n++){const a=rows.find(x=>x.order===n)||build(n),f=normalized.rows.find(x=>x.order===n);
  if(!a||a.units!=="100000000000"||a.naturalPermanent!==f.permanent||a.scaleError!=="1.000001 multiplicative"||a.lagRows.length!==n-2)throw Error("natural lag input "+n);
  const record=summary.rows.find(r=>r[0]===n);if(summary.unit!=="100000000000"||!record||["RoperatorUpper","minimumLagSum","maximumGradientLength","maximumLagOperator"].some((k,i)=>String(a[k])!==String(record[i+1])))throw Error("independent lag gate summary "+n);
  const R=BigInt(a.RoperatorUpper),m=BigInt(a.minimumLagSum),g=BigInt(a.maximumGradientLength),o=BigInt(a.maximumLagOperator);
  if(R<0n||R>1000000000n||m< -60000000000n||g<0n||g>10000000000n||o<0n||o>40000000000n)throw Error("natural lag bounds "+n);
  for(const row of a.lagRows){if(row.length!==3||BigInt(row[0])<m||BigInt(row[1])>g||BigInt(row[2])>o)throw Error("individual lag "+n);}
  values.push({order:n,RoperatorUpper:String(R),minimumLagSum:String(m),maximumGradientLength:String(g),maximumLagOperator:String(o)});
 }return values;
}
function verify(profile,records,summary,build){const firstLags=checkFirstLags(records,summary,build);return {...verifyKernels(profile),firstLags};}
module.exports={verify,verifyKernels,checkFirstLags};
if(require.main===module){
 const fs=require("fs"),read=p=>JSON.parse(fs.readFileSync(p,"utf8"));
 const summary=require("../../arithmetic/dense-lag-summary-110-119.json");
 const {allFirstMinors}=require("../../arithmetic/dense-first-minors"),{verify:lag}=require("../../arithmetic/exact-cofactor-lags");
 const records=process.argv[3]?read(process.argv[3]):require("./cutoff-110-full-lag-cache.json");
 console.log(JSON.stringify(verify(read(process.argv[2]),records,summary,n=>lag(n,allFirstMinors)),null,2));
}
