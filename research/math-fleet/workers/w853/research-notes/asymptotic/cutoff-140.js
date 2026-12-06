"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-two-sector-trial");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-140-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const signedCubic=require("./natural-omitted-cubic-125-169.json");
const {verify:checkLags}=require("./signed-natural-lags");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-140-small");
const medium=require("./cutoff-140-medium"), capacity=require("./cutoff-140-capacity");
function verify(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=140,U=169;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(235n**2n*1000n + 256000000n >= 311200000n,"natural even sector");
 check(BigInt(f.worst.upper)<=300585913n && BigInt(o.worst.upper)<=160009136n && BigInt(e.worst.upper)<=142829868n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,30),md=shape.verify(profile,N,145);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=304184449n && BigInt(md.minimumRawOverlap)>=207326577n && BigInt(md.maximumRawEntry)<=3420350000n,"perturbed geometry");
 const duals=[[35,97,101],[85,95,103],[145,92,105]].map(v=>dual(130,U,...v));
 const table=transport(130,U),halves=small.verify();check(halves.naturalStochasticLower>=1.14,"normalized natural lower");
 const bounds={K1:3.983,K2:13.210,halfRange2:6.100};
 for(let n=N;n<=U;n++){const row=signedCubic.rows.find(v=>v.order===n);check(row&&Object.entries(bounds).every(([k,c])=>row.best[k].upper<=c),"signed cubic omitted minors "+n);}
 const lags=checkLags(N,U);
 const raw=rawAbel(N,U),trial=eigen(N,U);
 return {rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,minors:bounds,signedNaturalLags:lags,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals),capacity:capacity.verify(profile,shape)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));