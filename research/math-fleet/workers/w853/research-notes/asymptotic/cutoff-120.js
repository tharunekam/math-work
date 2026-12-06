"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-two-sector-trial");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-120-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const tagged=require("./natural-omitted-tagged-100-124.json");
const normalized=require("../../arithmetic/natural-normalized-21-169.json");
const gram=require("./raw-prefix-gram"), rawMom=require("./natural-raw-assignment"), bridge=require("./cutoff-120-bridge");
const {verify:checkLags}=require("./signed-natural-lags");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-120-small");
const medium=require("./cutoff-120-medium"), capacity=require("./cutoff-120-capacity");
function verify(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=120,U=124;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(235n**2n*1000n + 256000000n >= 311200000n,"natural even sector");
 check(BigInt(f.worst.upper)<=341291740n && BigInt(o.worst.upper)<=181970979n && BigInt(e.worst.upper)<=161469670n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,45),md=shape.verify(profile,N,150);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=273917934n && BigInt(md.minimumRawOverlap)>=183964052n && BigInt(md.maximumRawEntry)<=3454057939n,"perturbed geometry");
 const duals=[[35,97,101],[55,96,102],[85,95,103],[120,93,104],[140,93,103],[150,92,104],[150,90,106]].map(t=>dual(N,U,...t));
 const table=transport(N,U);
 for(const n of Array.from({length:U-N+1},(_,i)=>N+i)){const a=normalized.rows.find(x=>x.order===n);check(a&&a.units==="1000000000000"&&BigInt(a.normalizedLower)>=1191000000000n&&BigInt(a.normalizedUpper)<=1192100000000n,"exact natural permanent "+n);}
 const halves=small.verify();
 const bounds={K1:3.905,K2:13.163,halfRange2:6.414};
 for(let n=N;n<=U;n++){const row=tagged.rows.find(v=>v.order===n);check(row&&Object.entries(bounds).every(([k,c])=>row[k]<=c),"tagged cubic omitted minors "+n);}
 const lags=checkLags(N,U);
 const raw=rawAbel(N,U),trial=eigen(N,U),prefixGram=gram.verify(N,U),rawTiers=[];
 for(const [cap,bound] of [[145,445],[180,465],[350,540],[480,620]]){const t=rawMom.verify(N,U,cap,100,100);check(t.upper[0]<=bound,"fixed natural row moment "+cap);rawTiers.push(t);}
 return {prefixGram,rawTiers,anchored:bridge.verify(),rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,minors:bounds,signedNaturalLags:lags,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals),capacity:capacity.verify(profile,shape)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));