"use strict";
const {verify:dual}=require("./path-assignment-dual");
const {verify:transport}=require("./path-entry-transport");
const {verify:calibrate}=require("./cutoff-200-calibration");
const {verify:entryMoments}=require("./natural-entry-moments");
const {verify:omit}=require("./natural-entry-omitted-wick");
const {verify:full}=require("./cutoff-350-fourier");
const {verify:sector}=require("./sector-fourier-natural");
const shape=require("./interpolation-shape"), small=require("./cutoff-200-small");
const medium=require("./cutoff-200-medium"), capacity=require("./cutoff-200-capacity");
function verify(profile){
 const check=(b,s)=>{if(!b)throw Error(s);},N=200,U=219;
 const cal=calibrate(),mom=entryMoments(N,U),f=full(N,U),o=sector(N,U,true),e=sector(N,U,false);
 check(272n**2n*1546n**2n + 754n**2n*1000n**2n >= 310940n*1546n**2n,"natural even sector");
 check(BigInt(f.worst.upper)<=224292496n && BigInt(o.worst.upper)<=118620965n && BigInt(e.worst.upper)<=107688207n,"Fourier energies");
 const natural=shape.verify(profile,N,0),sm=shape.verify(profile,N,30),md=shape.verify(profile,N,145);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 check(BigInt(sm.minimumRawOverlap)>=325720925n && BigInt(md.minimumRawOverlap)>=246132326n && BigInt(md.maximumRawEntry)<=3420350000n,"perturbed geometry");
 const duals=[[28,98,101],[80,96,102],[145,94,104]].map(v=>dual(N,U,...v));
 const table=transport(180,U),halves=small.verify();check(halves.naturalStochasticLower>=1.17,"normalized natural lower");
 const minors=omit(N,U,24,{secondTraceUnits:31094,entryUnits:1724,permanentLowerHundredths:117});
 check(minors.maxima.K1<=5.376 && minors.maxima.K2<=18.214 && minors.maxima.halfRange2<=7.549,"omitted moment bounds");
 return {orders:[N,U],exponentCoefficient:"1/256",calibration:cal,entryMoments:mom.upperBillionths,fourier:{full:f.worst,odd:o.worst,even:e.worst},natural,smallShape:sm,mediumShape:md,minors:minors.maxima,transport:table,assignmentDual:duals,small:halves,medium:medium.verify(table,duals),capacity:capacity.verify(profile,shape)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));