"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-two-sector-trial");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-125-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const tagged=require("./natural-omitted-tagged-125-169.json");
const gram=require("./raw-prefix-gram"), rawMom=require("./natural-raw-assignment"), bridge=require("./cutoff-125-bridge");
const {verify:checkLags}=require("./signed-natural-lags");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-125-small");
const medium=require("./cutoff-125-medium"), capacity=require("./cutoff-125-capacity");
function verify(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=125,U=139;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(235n**2n*1000n + 256000000n >= 311200000n,"natural even sector");
 check(BigInt(f.worst.upper)<=329985787n && BigInt(o.worst.upper)<=174812484n && BigInt(e.worst.upper)<=157336609n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,45),md=shape.verify(profile,N,150);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=277420546n && BigInt(md.minimumRawOverlap)>=189517470n && BigInt(md.maximumRawEntry)<=3454057939n,"perturbed geometry");
 const duals=[[35,97,101],[55,96,102],[85,95,103],[120,93,104],[150,90,106]].map(v=>dual(120,U,...v)).concat(dual(125,U,146,93,103));
 const table=transport(120,U),halves=small.verify();check(halves.naturalStochasticLower>=1.14,"normalized natural lower");
 const bounds={K1:3.840,K2:12.818,halfRange2:6.153};
 for(let n=N;n<=U;n++){const row=tagged.rows.find(v=>v.order===n);check(row&&Object.entries(bounds).every(([k,c])=>row[k]<=c),"tagged cubic omitted minors "+n);}
 const lags=checkLags(N,U);
 const raw=rawAbel(N,U),trial=eigen(N,U),prefixGram=gram.verify(N,U),rawTiers=[];
 for(const [cap,bound] of [[145,445],[180,465],[350,540],[480,620]]){const t=rawMom.verify(N,U,cap,100,100);check(t.upper[0]<=bound,"fixed natural row moment "+cap);rawTiers.push(t);}
 return {prefixGram,rawTiers,anchored:bridge.verify(),rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,minors:bounds,signedNaturalLags:lags,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals),capacity:capacity.verify(profile,shape)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));