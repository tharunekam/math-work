"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-trial-100");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-100-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const esp=require("./centered-esp-by-degree-21-169.json"),tensor=require("./tensor-band-schur"),assignment=require("./discrete-assignment-moments"),rawP2=require("./discrete-assignment-raw-second"),rawMass=require("./raw-mass-permutation-dual");
const normalized=require("../../arithmetic/natural-normalized-21-169.json");
const gram=require("./raw-prefix-gram"), rawMom=require("./natural-raw-assignment");
const {verify:checkLags}=require("./signed-natural-lags");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-100-small");
const medium=require("./cutoff-100-medium"), capacity=require("./cutoff-100-capacity");
function verifyKernels(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=100,U=109;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(235n**2n*1000n + 256000000n >= 311200000n,"natural even sector");
 check(BigInt(f.worst.upper)<=395988917n && BigInt(o.worst.upper)<=211775892n && BigInt(e.worst.upper)<=186597721n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,45),md=shape.verify(profile,N,150);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=256900044n && BigInt(md.minimumRawOverlap)>=157165061n && BigInt(md.maximumRawEntry)<=3454057939n,"perturbed geometry");
 const duals=[[35,97,101],[55,96,102],[85,95,103],[120,92,104],[140,92,104],[140,93,103],[150,90,106]].map(t=>dual(N,U,...t));
 const table=transport(N,U);
 for(const n of Array.from({length:U-N+1},(_,i)=>N+i)){const a=normalized.rows.find(x=>x.order===n);check(a&&a.units==="1000000000000"&&BigInt(a.normalizedLower)>=1191000000000n&&BigInt(a.normalizedUpper)<=1192150000000n,"exact natural permanent "+n);}
 const halves=small.verify();
 check(esp.unit===1000000,"coefficient table unit");for(let n=N;n<=U;n++){const row=esp.rows.find(v=>v.n===n);check(row&&row.squaredMillionths.length===n+1,"coefficient order");for(let j=0;j<=n;j++)check(row.squaredMillionths[j]<=(j>=7&&j<=n-7?1383000:1751000),"coefficient degree");}
 const coeff={whole:1.751,interior:1.383},tensorBounds=tensor.verify(N,U);check(tensorBounds.unit===1000000&&tensorBounds.signedUpper<=25550000&&tensorBounds.fullUpper<=25587000,"tensor norm");
 const h=assignment.verify(N,U,126,925,1033);
 const ranges=[[455,988924,1114625],[430,989489,1110002],[400,990174,1104359],[350,991332,1094733],[280,992953,1080671],[205,994757,1064572],[160,995850,1054174],[140,996347,1049306],[126,996698,1045783],[100,997356,1038937],[70,998123,1030368],[45,998780,1022357],[25,999311,1014909],[12,999665,1009019],[6,999830,1005630]];const verifiedRaw=ranges.map(([z,l,r])=>{const b=rawMass.verify(N,U,z);check(b.lo>=l&&b.hi<=r,"raw mass endpoints "+z);return b;});
 const lags=checkLags(N,U);
 const raw=rawAbel(N,U),trial=eigen(N,U),prefixGram=gram.verify(N,U),rawTiers=[];
 for(const [cap,bound] of [[145,445],[180,465],[350,540],[480,620]]){const t=cap<300?rawMom.verify(N,U,cap,100,100):rawP2.verify(N,U,cap,1000,1000);check(t.upper[0]<=bound,"fixed natural row moment "+cap);rawTiers.push(t);}
 return {prefixGram,rawTiers,scaledMomentAssignment:h,verifiedRaw,tensorBounds,rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,angular:coeff,signedNaturalLags:lags,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals,h),capacity:capacity.verify(profile,shape)};
}
function checkFirstLags(records,summary){
 const rows=Array.isArray(records)?records:records.rows;
 const values=[];for(let n=100;n<=109;n++){const a=rows.find(x=>x.order===n),f=normalized.rows.find(x=>x.order===n);
  if(!a||a.units!=="100000000000"||a.naturalPermanent!==f.permanent||a.scaleError!=="1.000001 multiplicative"||a.lagRows.length!==n-2)throw Error("natural lag input "+n);
  const gate=summary.rows.find(x=>x[0]===n);if(summary.unit!=="100000000000"||!gate||["RoperatorUpper","minimumLagSum","maximumGradientLength","maximumLagOperator"].some((k,i)=>String(a[k])!==String(gate[i+1])))throw Error("separate gate summary "+n);
  const R=BigInt(a.RoperatorUpper),m=BigInt(a.minimumLagSum),g=BigInt(a.maximumGradientLength),o=BigInt(a.maximumLagOperator);
  if(R<0n||R>600000000n||m< -44000000000n||g<0n||g>7500000000n||o<0n||o>36000000000n)throw Error("natural lag bounds "+n);
  for(const row of a.lagRows){if(row.length!==3||BigInt(row[0])<m||BigInt(row[1])>g||BigInt(row[2])>o)throw Error("individual lag "+n);}
  values.push({order:n,RoperatorUpper:String(R),minimumLagSum:String(m),maximumGradientLength:String(g),maximumLagOperator:String(o)});
 }return values;
}
function verify(profile,records,summary){const firstLags=checkFirstLags(records,summary);return {...verifyKernels(profile),firstLags};}
module.exports={verify,verifyKernels,checkFirstLags};
if(require.main===module){const fs=require("fs"),read=p=>JSON.parse(fs.readFileSync(p,"utf8"));const rows=process.argv[3]?read(process.argv[3]):require("./cutoff-100-full-lag-cache.json");console.log(JSON.stringify(verify(read(process.argv[2]),rows,require("../../arithmetic/dense-lag-summary-100-109.json")),null,2));}
