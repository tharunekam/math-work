"use strict";
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-220-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const {verify:omit}=require("./natural-entry-omitted-wick");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-220-small");
const medium=require("./cutoff-220-medium"), capacity=require("./cutoff-220-capacity");
function verify(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=220,U=259;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(272n**2n*1546n**2n + 754n**2n*1000n**2n >= 310940n*1546n**2n,"natural even sector");
 check(BigInt(f.worst.upper)<=207390000n && BigInt(o.worst.upper)<=109520000n && BigInt(e.worst.upper)<=99950000n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,30),md=shape.verify(profile,N,145);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=330605190n && BigInt(md.minimumRawOverlap)>=255040000n && BigInt(md.maximumRawEntry)<=3420350000n,"perturbed geometry");
 const table=transport(N,U),halves=small.verify();check(halves.naturalStochasticLower>=1.17,"normalized natural lower");
 const minors=omit(N,U,24,{secondTraceUnits:31094,entryUnits:1724,permanentLowerHundredths:117});
 check(minors.maxima.K1<=5.285 && minors.maxima.K2<=17.793 && minors.maxima.halfRange2<=7.281,"omitted moment bounds");
 return {orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,minors:minors.maxima,transport:table,small:halves,medium:medium.verify(table),capacity:capacity.verify(profile,shape)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));