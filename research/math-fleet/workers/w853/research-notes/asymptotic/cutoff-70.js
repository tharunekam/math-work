"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-trial-70");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-70-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const esp=require("./centered-esp-by-degree-21-169.json"),tensor=require("./tensor-band-schur"),assignment=require("./discrete-assignment-moments-90"),rawP2=require("./discrete-assignment-raw-second"),rawMass=require("./raw-mass-permutation-dual");
const normalized=require("../../arithmetic/natural-normalized-21-169.json");
const gram=require("./raw-prefix-gram"), rawMom=require("./natural-raw-assignment");
const {verify:checkLags}=require("./signed-natural-lags");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-70-small");
const medium=require("./cutoff-70-medium"), capacity=require("./cutoff-70-capacity");
function verifyKernels(profile,records){
 const check=(b,s)=>{if(!b)throw Error(s);},N=70,U=79;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(235n**2n*1000n + 256500000n >= 311230000n,"natural even sector");
 check(BigInt(f.worst.upper)<=528640027n && BigInt(o.worst.upper)<=284136323n && BigInt(e.worst.upper)<=247600784n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,45),md=shape.verify(profile,N,150);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=216155670n && BigInt(md.minimumRawOverlap)>=93737805n && BigInt(md.maximumRawEntry)<=3454057939n,"perturbed geometry");
 const duals=[[25,97,101],[35,97,101],[55,96,102],[85,95,103],[120,92,104],[140,92,104],[140,93,103],[150,90,106]].map(t=>dual(N,U,...t));
 const table=transport(N,U);
 for(const n of Array.from({length:U-N+1},(_,i)=>N+i)){const a=normalized.rows.find(x=>x.order===n);check(a&&a.units==="1000000000000"&&BigInt(a.normalizedLower)>=1191000000000n&&BigInt(a.normalizedUpper)<=1192610000000n,"exact natural permanent "+n);}
 const mark=require("./marked-natural-band-gram").verify(N,U);check(mark.units===1000000000000&&mark.diagonal<=4854000000000&&mark.offDiagonal<=113000000000,"marked lag Gram");
 const cap=[66000000n,160000000n,74000000n,104000000n];for(let j=0;j<4;j++)check(BigInt(mom.upperBillionths[j])<=cap[j],"natural higher entry moment");
 const rawSquared=[];for(let n=N;n<=U;n++){const v=require("./raw-squared-lag-gram").verify(n,n);check(v.lowerAdjacentSquaredProduct>0&&v.rawLowerUnits>=-3420000000&&v.diagonalGram<=109000000000&&v.offGram<=106000000000,"raw second moment and marked gradient");rawSquared.push(v);}
 const centered=require("./centered-schur-inputs").verify(N,U,18),naturalUpper=[0,2001,311223380,65937271,159972669,73651259,103263880,68151464,76549933,60492282,61725545,53464912,52392760,47606457,45941179,42847022,41175570,38988102,37489215,35837021,34543927,33237288,32135089,31068779,30130132,29240808,28438322,27684905,26994838,26348977,25751801,25192949,24672909,24185612,23730053,23302366,22901098],projectedUpper=[0,311223381,52546137,97068023,46536685,54446516,39481401,39794428,33866776,32651484,29671623,28348310,26558428,25430524,24220935,23314599,22435135,21715343,21046108];
 for(let j=2;j<=18;j++)check(centered.unit===1000000000&&centered.upper[j]<=naturalUpper[j]&&centered.centered[j]<=projectedUpper[j],"natural projected Schur power");
 const kernelCounts=require("./connected-kernel-counts").verify(14);
 const globalTiers=[[25,973,1008],[30,969,1009],[32,968,1010],[35,965,1011],[38,963,1012],[40,962,1012],[45,958,1014],[50,954,1016],[60,947,1020]].map(t=>require("./global-assignment-moments").verify(N,U,...t));
 const halves=small.verify(records);
 const overlap=require("./all-permutation-raw-overlap").verify(N,U);check(overlap.overlap>=281830000,"common raw overlap");
 const block=require("./cutoff-70-block").verify(profile,shape);
 check(esp.unit===1000000,"coefficient table unit");for(let n=N;n<=U;n++){const row=esp.rows.find(v=>v.n===n);check(row&&row.squaredMillionths.length===n+1,"coefficient order");for(let j=0;j<=n;j++)check(row.squaredMillionths[j]<=small.degreeCaps[j]&&row.squaredMillionths[j]<=(j>=7&&j<=n-7?1397000:1751000),"coefficient degree");}
 const coeff={whole:1.751,interior:1.397},tensorBounds=tensor.verify(N,U);check(tensorBounds.unit===1000000&&tensorBounds.signedUpper<=25550000&&tensorBounds.fullUpper<=25587000,"tensor norm");
  const h=[[30,969,1009],[32,968,1010],[35,965,1011],[38,963,1012],[40,962,1012],[45,958,1014],[50,954,1016],[60,947,1020],[75,936,1026],[80,932,1028],[85,928,1030]].map(args=>assignment.verify(N,U,...args));
 const ranges=[[470,984221,1152183],[460,984534,1149765],[430,985442,1142462],[400,986356,1135033],[350,987918,1122389],[280,990183,1103997],[205,992656,1083019],[160,994179,1069511],[145,994699,1064808],[140,994874,1063206],[130,995226,1059977],[126,995367,1058661],[110,995935,1053281],[100,996283,1049815],[85,996813,1044432],[80,996992,1042585],[75,997172,1040699],[70,997353,1038775],[60,997718,1034810],[45,998275,1028501],[35,998651,1023913],[25,999025,1018962],[12,999524,1011458],[6,999760,1007111],[52,998014,1031503],[53,997977,1031925],[54,997940,1032342],[55,997903,1032758],[57,997829,1033585],[58,997792,1033996]];const verifiedRaw=ranges.map(([z,l,r])=>{const b=rawMass.verify(N,U,z);check(b.lo>=l&&b.hi<=r,"raw mass endpoints "+z);return b;});
 const lags=checkLags(N,U);
 const raw=rawAbel(N,U),trial=eigen(N,U),prefixGram=gram.verify(N,U),rawTiers=[];
 for(const [cap,bound] of [[145,457],[180,476],[350,590],[480,739]]){const t=rawP2.verify(N,U,cap,1000,1000);check(t.upper[0]<=bound,"fixed natural row moment "+cap);rawTiers.push(t);}
 return {globalTiers,kernelCounts,rawSquared,centered,markedGram:mark,prefixGram,rawTiers,overlap,block,scaledMomentAssignment:h,verifiedRaw,tensorBounds,rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,angular:coeff,signedNaturalLags:lags,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals,h,globalTiers),capacity:capacity.verify(profile,shape)};
}
function checkFirstLags(records,summary){
 const rows=Array.isArray(records)?records:records.rows;
 const values=[];for(let n=70;n<=79;n++){const a=rows.find(x=>x.order===n),f=normalized.rows.find(x=>x.order===n);
  if(!a||a.units!=="100000000000"||a.naturalPermanent!==f.permanent||a.scaleError!=="1.000001 multiplicative"||a.lagRows.length!==n-2)throw Error("natural lag input "+n);
  const gate=summary.rows.find(x=>x[0]===n);if(summary.unit!=="100000000000"||!gate||["RoperatorUpper","minimumLagSum","maximumGradientLength","maximumLagOperator"].some((k,i)=>String(a[k])!==String(gate[i+1])))throw Error("separate gate summary "+n);
  const R=BigInt(a.RoperatorUpper),m=BigInt(a.minimumLagSum),g=BigInt(a.maximumGradientLength),o=BigInt(a.maximumLagOperator);
  if(R<0n||R>590000000n||m< -53500000000n||g<0n||g>8500000000n||o<0n||o>40100000000n)throw Error("natural lag bounds "+n);
  for(const row of a.lagRows){if(row.length!==3||BigInt(row[0])<m||BigInt(row[0])>53500000000n||BigInt(row[1])>g||BigInt(row[2])>o)throw Error("individual lag "+n);}
  values.push({order:n,RoperatorUpper:String(R),minimumLagSum:String(m),maximumGradientLength:String(g),maximumLagOperator:String(o)});
 }return values;
}
function verify(profile,records,summary){const firstLags=checkFirstLags(records,summary);return {...verifyKernels(profile,Array.isArray(records)?records:records.rows),firstLags};}
module.exports={verify,verifyKernels,checkFirstLags};
if(require.main===module){const fs=require("fs"),read=p=>JSON.parse(fs.readFileSync(p,"utf8"));const rows=process.argv[3]?read(process.argv[3]):require("./cutoff-70-full-lag-cache.json");console.log(JSON.stringify(verify(read(process.argv[2]),rows,require("../../arithmetic/dense-lag-summary-70-79.json")),null,2));}
