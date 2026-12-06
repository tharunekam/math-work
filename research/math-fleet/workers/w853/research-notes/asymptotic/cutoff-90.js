"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-trial-90");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-90-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const esp=require("./centered-esp-by-degree-21-169.json"),tensor=require("./tensor-band-schur"),assignment=require("./discrete-assignment-moments-90"),rawP2=require("./discrete-assignment-raw-second"),rawMass=require("./raw-mass-permutation-dual");
const normalized=require("../../arithmetic/natural-normalized-21-169.json");
const gram=require("./raw-prefix-gram"), rawMom=require("./natural-raw-assignment");
const {verify:checkLags}=require("./signed-natural-lags");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-90-small");
const medium=require("./cutoff-90-medium"), capacity=require("./cutoff-90-capacity");
function verifyKernels(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=90,U=99;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(235n**2n*1000n + 256000000n >= 311200000n,"natural even sector");
 check(BigInt(f.worst.upper)<=431382677n && BigInt(o.worst.upper)<=231215398n && BigInt(e.worst.upper)<=202961642n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,45),md=shape.verify(profile,N,150);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=245970491n && BigInt(md.minimumRawOverlap)>=140062579n && BigInt(md.maximumRawEntry)<=3454057939n,"perturbed geometry");
 const duals=[[25,97,101],[35,97,101],[55,96,102],[85,95,103],[120,92,104],[140,92,104],[140,93,103],[150,90,106]].map(t=>dual(N,U,...t));
 const table=transport(N,U);
 for(const n of Array.from({length:U-N+1},(_,i)=>N+i)){const a=normalized.rows.find(x=>x.order===n);check(a&&a.units==="1000000000000"&&BigInt(a.normalizedLower)>=1191000000000n&&BigInt(a.normalizedUpper)<=1192300000000n,"exact natural permanent "+n);}
 const halves=small.verify();
 const overlap=require("./all-permutation-raw-overlap").verify(N,U);check(overlap.overlap>=281927117,"common raw overlap");
 const block=require("./cutoff-90-block").verify(profile,shape);
 check(esp.unit===1000000,"coefficient table unit");for(let n=N;n<=U;n++){const row=esp.rows.find(v=>v.n===n);check(row&&row.squaredMillionths.length===n+1,"coefficient order");for(let j=0;j<=n;j++)check(row.squaredMillionths[j]<=small.degreeCaps[j]&&row.squaredMillionths[j]<=(j>=7&&j<=n-7?1388000:1751000),"coefficient degree");}
 const coeff={whole:1.751,interior:1.388},tensorBounds=tensor.verify(N,U);check(tensorBounds.unit===1000000&&tensorBounds.signedUpper<=25550000&&tensorBounds.fullUpper<=25587000,"tensor norm");
  const h=[[80,946,1021],[60,956,1015],[45,965,1011],[35,971,1008]].map(args=>assignment.verify(N,U,...args));
 const ranges=[[455,987799,1123714],[430,988415,1118688],[400,989162,1112584],[350,990432,1102150],[280,992227,1086935],[205,994202,1069539],[160,995418,1058305],[140,995961,1053057],[126,996346,1049256],[100,997073,1041878],[80,997642,1035820],[75,997783,1034241],[70,997924,1032641],[60,998210,1029321],[45,998646,1024015],[35,998940,1020179],[25,999238,1016013],[12,999628,1009670],[6,999812,1006001]];const verifiedRaw=ranges.map(([z,l,r])=>{const b=rawMass.verify(N,U,z);check(b.lo>=l&&b.hi<=r,"raw mass endpoints "+z);return b;});
 const lags=checkLags(N,U);
 const raw=rawAbel(N,U),trial=eigen(N,U),prefixGram=gram.verify(N,U),rawTiers=[];
 for(const [cap,bound] of [[145,445],[180,465],[350,540],[480,630]]){const t=rawP2.verify(N,U,cap,1000,1000);check(t.upper[0]<=bound,"fixed natural row moment "+cap);rawTiers.push(t);}
 return {prefixGram,rawTiers,overlap,block,scaledMomentAssignment:h,verifiedRaw,tensorBounds,rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,angular:coeff,signedNaturalLags:lags,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals,h),capacity:capacity.verify(profile,shape)};
}
function checkFirstLags(records,summary){
 const rows=Array.isArray(records)?records:records.rows;
 const values=[];for(let n=90;n<=99;n++){const a=rows.find(x=>x.order===n),f=normalized.rows.find(x=>x.order===n);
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
if(require.main===module){const fs=require("fs"),read=p=>JSON.parse(fs.readFileSync(p,"utf8"));const rows=process.argv[3]?read(process.argv[3]):require("./cutoff-90-full-lag-cache.json");console.log(JSON.stringify(verify(read(process.argv[2]),rows,require("../../arithmetic/dense-lag-summary-90-99.json")),null,2));}
