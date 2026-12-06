"use strict";
const {verify:rawAbel}=require("./raw-abel-scale");
const {verify:eigen}=require("./signed-odd-natural-trial");
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-170-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const {verify:omit}=require("./natural-omitted-signed-quadratic");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-170-small");
const medium=require("./cutoff-170-medium"), capacity=require("./cutoff-170-capacity");
function verify(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=170,U=199;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(272n**2n*1546n**2n + 754n**2n*1000n**2n >= 311000n*1546n**2n,"natural even sector");
 check(BigInt(f.worst.upper)<=256379717n && BigInt(o.worst.upper)<=135898400n && BigInt(e.worst.upper)<=122402790n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,30),md=shape.verify(profile,N,145);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=316589763n && BigInt(md.minimumRawOverlap)>=229594397n && BigInt(md.maximumRawEntry)<=3420350000n,"perturbed geometry");
 const duals=[[35,97,101],[85,95,103],[145,93,105]].map(v=>dual(N,U,...v));
 const table=transport(160,U),halves=small.verify();check(halves.naturalStochasticLower>=1.16,"normalized natural lower");
 const minors=omit(N,U,24,{secondTraceUnits:31100,secondTraceLowerUnits:31087,entryUnits:1724,permanentLowerHundredths:116,rowLowerUnits:161,rowUpperUnits:391});
 check(minors.maxima.K1<=4.781 && minors.maxima.K2<=15.332 && minors.maxima.halfRange2<=7.173,"omitted moment bounds");
 const raw=rawAbel(N,U),trial=eigen(N,U);
 return {rawAbel:raw,oddTrial:trial,orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,minors:minors.maxima,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals),capacity:capacity.verify(profile,shape)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));