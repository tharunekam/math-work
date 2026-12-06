"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-trial-80");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-80-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const esp=require("./centered-esp-by-degree-21-169.json"),tensor=require("./tensor-band-schur"),assignment=require("./discrete-assignment-moments-90"),rawP2=require("./discrete-assignment-raw-second"),rawMass=require("./raw-mass-permutation-dual");
const normalized=require("../../arithmetic/natural-normalized-21-169.json");
const gram=require("./raw-prefix-gram"), rawMom=require("./natural-raw-assignment");
const {verify:checkLags}=require("./signed-natural-lags");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-80-small");
const medium=require("./cutoff-80-medium"), capacity=require("./cutoff-80-capacity");
function verifyKernels(profile,records){
 const check=(b,s)=>{if(!b)throw Error(s);},N=80,U=89;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(235n**2n*1000n + 256000000n >= 311200000n,"natural even sector");
 check(BigInt(f.worst.upper)<=474298702n && BigInt(o.worst.upper)<=254770903n && BigInt(e.worst.upper)<=222797455n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,45),md=shape.verify(profile,N,150);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=232709814n && BigInt(md.minimumRawOverlap)>=119365737n && BigInt(md.maximumRawEntry)<=3454057939n,"perturbed geometry");
 const duals=[[25,97,101],[35,97,101],[55,96,102],[85,95,103],[120,92,104],[140,92,104],[140,93,103],[150,90,106]].map(t=>dual(N,U,...t));
 const table=transport(N,U);
 for(const n of Array.from({length:U-N+1},(_,i)=>N+i)){const a=normalized.rows.find(x=>x.order===n);check(a&&a.units==="1000000000000"&&BigInt(a.normalizedLower)>=1191000000000n&&BigInt(a.normalizedUpper)<=1192410000000n,"exact natural permanent "+n);}
 const mark=require("./marked-natural-band-gram").verify(N,U);check(mark.units===1000000000000&&mark.diagonal<=4243000000000&&mark.offDiagonal<=88000000000,"marked lag Gram");
 const cap=[66000000n,160000000n,74000000n,104000000n];for(let j=0;j<4;j++)check(BigInt(mom.upperBillionths[j])<=cap[j],"natural higher entry moment");
 const halves=small.verify(records);
 const overlap=require("./all-permutation-raw-overlap").verify(N,U);check(overlap.overlap>=281900000,"common raw overlap");
 const block=require("./cutoff-80-block").verify(profile,shape);
 check(esp.unit===1000000,"coefficient table unit");for(let n=N;n<=U;n++){const row=esp.rows.find(v=>v.n===n);check(row&&row.squaredMillionths.length===n+1,"coefficient order");for(let j=0;j<=n;j++)check(row.squaredMillionths[j]<=small.degreeCaps[j]&&row.squaredMillionths[j]<=(j>=7&&j<=n-7?1391000:1751000),"coefficient degree");}
 const coeff={whole:1.751,interior:1.391},tensorBounds=tensor.verify(N,U);check(tensorBounds.unit===1000000&&tensorBounds.signedUpper<=25550000&&tensorBounds.fullUpper<=25587000,"tensor norm");
  const h=[[32,970,1009],[35,969,1009],[40,965,1011],[45,962,1012],[50,959,1014],[60,952,1017],[75,943,1022]].map(args=>assignment.verify(N,U,...args));
 const ranges=[[455,986422,1134762],[430,987096,1129275],[400,987919,1122575],[350,989320,1111166],[280,991341,1094536],[205,993516,1075549],[160,994877,1063308],[140,995493,1057589],[126,995917,1053459],[100,996721,1045423],[80,997354,1038846],[75,997514,1037128],[70,997675,1035375],[60,997999,1031779],[45,998483,1026014],[35,998810,1021869],[25,999143,1017325],[12,999583,1010448],[6,999789,1006472],[460,986288,1135853]];const verifiedRaw=ranges.map(([z,l,r])=>{const b=rawMass.verify(N,U,z);check(b.lo>=l&&b.hi<=r,"raw mass endpoints "+z);return b;});
 const lags=checkLags(N,U);
 const raw=rawAbel(N,U),trial=eigen(N,U),prefixGram=gram.verify(N,U),rawTiers=[];
 for(const [cap,bound] of [[145,448],[180,466],[350,546],[480,676]]){const t=rawP2.verify(N,U,cap,1000,1000);check(t.upper[0]<=bound,"fixed natural row moment "+cap);rawTiers.push(t);}
 return {markedGram:mark,prefixGram,rawTiers,overlap,block,scaledMomentAssignment:h,verifiedRaw,tensorBounds,rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,angular:coeff,signedNaturalLags:lags,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals,h),capacity:capacity.verify(profile,shape)};
}
function checkFirstLags(records,summary){
 const rows=Array.isArray(records)?records:records.rows;
 const values=[];for(let n=80;n<=89;n++){const a=rows.find(x=>x.order===n),f=normalized.rows.find(x=>x.order===n);
  if(!a||a.units!=="100000000000"||a.naturalPermanent!==f.permanent||a.scaleError!=="1.000001 multiplicative"||a.lagRows.length!==n-2)throw Error("natural lag input "+n);
  const gate=summary.rows.find(x=>x[0]===n);if(summary.unit!=="100000000000"||!gate||["RoperatorUpper","minimumLagSum","maximumGradientLength","maximumLagOperator"].some((k,i)=>String(a[k])!==String(gate[i+1])))throw Error("separate gate summary "+n);
  const R=BigInt(a.RoperatorUpper),m=BigInt(a.minimumLagSum),g=BigInt(a.maximumGradientLength),o=BigInt(a.maximumLagOperator);
  if(R<0n||R>510000000n||m< -47100000000n||g<0n||g>7000000000n||o<0n||o>35400000000n)throw Error("natural lag bounds "+n);
  for(const row of a.lagRows){if(row.length!==3||BigInt(row[0])<m||BigInt(row[0])>47100000000n||BigInt(row[1])>g||BigInt(row[2])>o)throw Error("individual lag "+n);}
  values.push({order:n,RoperatorUpper:String(R),minimumLagSum:String(m),maximumGradientLength:String(g),maximumLagOperator:String(o)});
 }return values;
}
function verify(profile,records,summary){const firstLags=checkFirstLags(records,summary);return {...verifyKernels(profile,Array.isArray(records)?records:records.rows),firstLags};}
module.exports={verify,verifyKernels,checkFirstLags};
if(require.main===module){const fs=require("fs"),read=p=>JSON.parse(fs.readFileSync(p,"utf8"));const rows=process.argv[3]?read(process.argv[3]):require("./cutoff-80-full-lag-cache.json");console.log(JSON.stringify(verify(read(process.argv[2]),rows,require("../../arithmetic/dense-lag-summary-80-89.json")),null,2));}
