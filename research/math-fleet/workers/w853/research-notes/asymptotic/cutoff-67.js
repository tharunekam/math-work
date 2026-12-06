"use strict";
const shape=require("./interpolation-shape"),small=require("./cutoff-67-small"),medium=require("./cutoff-67-medium"),capacity=require("./cutoff-61-capacity"),block=require("./cutoff-61-block");
const normalized=require("../../arithmetic/natural-normalized-21-169.json"),esp=require("./centered-esp-by-degree-21-169.json");
function check(b,s){if(!b)throw Error(s);}
function verifyKernels(profile,records){
 const N=61,U=69,first=67,last=69,cal=require("./cutoff-61-calibration").verify(),t=mod=>require(mod).verify(N,U);
 const f=t("./cutoff-350-fourier"),o=require("./sector-fourier-natural").verify(N,U,true),e=require("./sector-fourier-natural").verify(N,U,false);
 check(235n**2n*1000n+256500000n>=311340000n,"natural even sector");
 check(BigInt(f.worst.upper)<=590055710n&&BigInt(o.worst.upper)<=314467880n&&BigInt(e.worst.upper)<=279681321n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,45),md=shape.verify(profile,N,150);
 check(BigInt(natural.maximumRawEntry)<=1724000000n&&BigInt(sm.minimumRawOverlap)>=197248230n&&BigInt(md.minimumRawOverlap)>=64573663n&&BigInt(md.maximumRawEntry)<=3454057939n,"finite raw geometry");
 for(let n=N;n<=U;n++){const r=normalized.rows.find(v=>v.order===n);check(r&&r.units==="1000000000000"&&BigInt(r.normalizedLower)>=1191000000000n&&BigInt(r.normalizedUpper)<=1192850000000n,"natural baseline");if(n>=first)check(BigInt(r.normalizedUpper)<=1192675000000n,"declared plateau baseline");}
 const sc=t("./tensor-band-schur");check(sc.unit===1000000&&sc.signedUpper<=25550000&&sc.fullUpper<=25587000,"tensor bounds");
 const mark=t("./marked-natural-band-gram");check(mark.units===1000000000000&&mark.diagonal<=5578000000000&&mark.offDiagonal<=146000000000,"raw cut Gram");
 const rawSquared=[];for(let n=N;n<=U;n++){const x=require("./raw-squared-lag-gram").verify(n,n);check(x.lowerAdjacentSquaredProduct>0&&x.rawLowerUnits>=-3390000000&&x.diagonalGram<=125000000000&&x.offGram<=121000000000,"raw second gradient");rawSquared.push(x);}
 const schur=require("./centered-schur-inputs").verify(N,U,18),pure=[0,2001,311330093,66034637,160149641,73839869,103512651,68424903,76872555,60846158,62122592,53896095,52863656,48112401,46484605,43425376,41789730,39636520,38171996,36553088,35292995,34018497,32947958,31912545,31004213,30144486,29370966,28645820,27983372,27364450,26793557,26260322,25765251,25302275,24870402,24465771,24086944],proj=[0,311330094,52664325,97307657,46813907,54824621,39914274,40312860,34446277,33305818,30387351,29130678,27399448,26331288,25176148,24323392,23493600,22821762,22197351];
 for(let j=2;j<=18;j++)check(schur.unit===1000000000&&schur.upper[j]<=pure[j]&&schur.centered[j]<=proj[j],"projected true power");
 const counted=require("./connected-kernel-counts").verify(14),overlap=t("./all-permutation-raw-overlap");check(overlap.overlap>=281819000,"all-band raw overlap");
 const fullCounts=require("./reflected-excess-two").catalogue(14),roundCounts=require("./reflected-core-catalogue").catalogue(14,2);
 for(const [k,ce] of counted.connectedLabelledPairCounts.map(v=>v.slice(0,2))){let fac=1n;for(let i=1;i<=k;i++)fac*=BigInt(i);check(BigInt(fullCounts.total[k])*fac===BigInt(fullCounts.unit)*BigInt(ce),"reflected graph count");check(BigInt(roundCounts.weights[k])*fac>=BigInt(roundCounts.unit)*BigInt(ce),"outward reflected totals");}
 const rawAbel=t("./raw-abel-scale"),prefix=t("./raw-prefix-gram"),signed=t("./signed-natural-lags"),trial=t("./signed-odd-trial-61"),table=t("./path-entry-transport");
 const tiers=[[20,975,1007],[24,971,1008],[28,968,1010],[32,964,1011],[35,961,1012],[40,957,1014],[45,953,1016],[50,949,1019],[55,944,1021],[60,940,1023]],hung=require("./discrete-assignment-moments-90"),prices=tiers.map(z=>hung.verify(N,U,...z)),moments=tiers.map(z=>require("./global-assignment-moments").verify(N,U,...z));
 prices.push(hung.verify(first,last,21,975,1008));
 const rawRows=[[470,982140,1170427],[460,982493,1167693],[430,983514,1159454],[400,984538,1151079],[350,986290,1136848],[280,988847,1116124],[205,991659,1092581],[160,993372,1077447],[145,993960,1072172],[140,994157,1070388],[130,994554,1066772],[126,994714,1065299],[110,995361,1059292],[100,995769,1055424],[85,996375,1049397],[80,996576,1047333],[75,996779,1045244],[70,996982,1043102],[60,997395,1038690],[45,998026,1031620],[35,998454,1026565],[25,998889,1021014],[12,999455,1012622],[6,999724,1007804],[52,997730,1034983],[53,997688,1035456],[54,997646,1035924],[55,997604,1036390],[57,997520,1037318],[58,997479,1037775]].map(([z,l,h])=>{const r=require("./raw-mass-permutation-dual").verify(N,U,z);check(r.lo>=l&&r.hi<=h,"raw permutation endpoints");return r;});
 const rawP2=[[145,467],[180,488],[350,633],[480,801]].map(([z,h])=>{const r=require("./discrete-assignment-raw-second").verify(N,U,z,1000,1000);check(r.upper[0]<=h,"raw second moment");return r;});
 check(esp.unit===1000000,"angular units");for(let n=N;n<=U;n++){const row=esp.rows.find(v=>v.n===n);for(let j=0;j<=n;j++)check(row.squaredMillionths[j]<=small.degreeCaps[j]&&row.squaredMillionths[j]<=(j>=7&&j<=n-7?1402000:1751000),"angular coefficient");}
 for(let n=first;n<=last;n++)for(let L=0;L<=n*n;L+=2)check(100000*L<=2040*n*n||100000*L>=2049*n*n,"discrete energy interval");
 return {orders:[first,last],calibrations:[N,U],exponentCoefficient:"1/256",cal,sc,mark,rawSquared,schur,kernelCounts:counted,overlap,rawAbel,prefix,signed,trial,table,prices,moments,rawRows,rawP2,natural,smallShape:sm,mediumShape:md,fourier:[f.worst,o.worst,e.worst],small:small.verify(records.filter(r=>r.order>=first&&r.order<=last)),medium:medium.verify(prices,moments,table),block:block.verify(profile,shape),capacity:capacity.verify(profile,shape)};
}
function checkFirstLags(records,summary){
 const rows=Array.isArray(records)?records:records.rows;
 const values=[];for(let n=67;n<=69;n++){const a=rows.find(x=>x.order===n),f=normalized.rows.find(x=>x.order===n);
  if(!a||a.units!=="100000000000"||a.naturalPermanent!==f.permanent||a.scaleError!=="1.000001 multiplicative"||a.lagRows.length!==n-2)throw Error("natural lag input "+n);
  const gate=summary.rows.find(x=>x[0]===n);if(summary.unit!=="100000000000"||!gate||["RoperatorUpper","minimumLagSum","maximumGradientLength","maximumLagOperator"].some((k,i)=>String(a[k])!==String(gate[i+1])))throw Error("separate gate summary "+n);
  const R=BigInt(a.RoperatorUpper),m=BigInt(a.minimumLagSum),g=BigInt(a.maximumGradientLength),o=BigInt(a.maximumLagOperator);
  if(R<0n||R>608000000n||m< -55800000000n||g<0n||g>8900000000n||o<0n||o>41700000000n)throw Error("natural lag bounds "+n);
  for(const row of a.lagRows){if(row.length!==3||BigInt(row[0])<m||BigInt(row[0])>55800000000n||BigInt(row[1])>g||BigInt(row[2])>o)throw Error("individual lag "+n);}
  values.push({order:n,RoperatorUpper:String(R),minimumLagSum:String(m),maximumGradientLength:String(g),maximumLagOperator:String(o)});
 }return values;
}
function verify(profile,records,summary){const firstLags=checkFirstLags(records,summary);return {...verifyKernels(profile,Array.isArray(records)?records:records.rows),firstLags};}
module.exports={verify,verifyKernels,checkFirstLags};
if(require.main===module){const fs=require("fs"),read=p=>JSON.parse(fs.readFileSync(p,"utf8"));const rows=process.argv[3]?read(process.argv[3]):require("./cutoff-61-full-lag-cache.json");console.log(JSON.stringify(verify(read(process.argv[2]),rows,require("../../arithmetic/dense-lag-summary-61-69.json")),null,2));}
