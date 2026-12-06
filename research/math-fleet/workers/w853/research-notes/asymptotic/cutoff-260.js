"use strict";
const {verify:calibrate}=require("./cutoff-260-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const {verify:omit}=require("./natural-entry-omitted-wick");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-260-small");
const medium=require("./cutoff-260-medium"), capacity=require("./cutoff-260-capacity");
function verify(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=260,U=314;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(272n**2n*1546n**2n + 754n**2n*1000n**2n >= 310940n*1546n**2n,"natural even sector");
 check(BigInt(f.worst.upper)<=180850000n && BigInt(o.worst.upper)<=95160000n && BigInt(e.worst.upper)<=87850000n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,30),md=shape.verify(profile,N,155);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=338370000n && BigInt(md.minimumRawOverlap)>=264960000n && BigInt(md.maximumRawEntry)<=3487490000n,"perturbed geometry");
 const halves=small.verify();check(halves.naturalStochasticLower>=1.17,"normalized natural lower");
 const minors=omit(N,U,24,{secondTraceUnits:31094,entryUnits:1724,permanentLowerHundredths:117});
 check(minors.maxima.K1<=5.159 && minors.maxima.K2<=17.216 && minors.maxima.halfRange2<=6.922,"omitted moment bounds");
 return {orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,minors:minors.maxima,small:halves,medium:medium.verify(),capacity:capacity.verify(profile,shape)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));