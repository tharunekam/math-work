"use strict";
const calibration = require("./cutoff-315-calibration");
const fullFourier = require("./cutoff-350-fourier");
const sectorFourier = require("./sector-fourier-natural");
const deletion = require("./natural-omitted-wick");
const shape = require("./interpolation-shape");
const small = require("./cutoff-315-small");
const medium = require("./cutoff-315-medium");
const capacity = require("./cutoff-315-capacity");
function verify(profile) {
 const check=(b,description)=>{if(!b)throw Error(description);};
 const calibrationResult=calibration.verify(), natural=shape.verify(profile,315,0);
 check(BigInt(natural.maximumRawEntry)<=1724000000n,"natural entry");
 // Positive odd eigenvalue at least 754/1546 and tr B0^2 <= .31091, by calibration.
 check(272n**2n*1546n**2n + 754n**2n*1000n**2n >= 310910n*1546n**2n,"even spectral cap");
 const all=fullFourier.verify(315,349),odd=sectorFourier.verify(315,349,true),even=sectorFourier.verify(315,349,false);
 check(BigInt(all.worst.upper)<=154670000n && BigInt(odd.worst.upper)<=80850000n && BigInt(even.worst.upper)<=76200000n,"full and sector Fourier constants");
 const smallShape=shape.verify(profile,315,25),mediumShape=shape.verify(profile,315,150);
 check(BigInt(smallShape.minimumRawOverlap)>=350650000n && BigInt(mediumShape.minimumRawOverlap)>=282050000n,"path overlaps");
 check(BigInt(mediumShape.maximumRawEntry)<=3454060000n,"perturbed entry");
 const smallResult=small.verify();
 check(smallResult.naturalStochasticLower>=1.18,"natural normalized permanent");
 const minor=deletion.verify(315,349,26);
 check(minor.maxima.K1<=6.693 && minor.maxima.K2<=20.575 && minor.maxima.halfRange2<=7.841,"omitted-coordinate bounds");
 return {orders:[315,349],exponentCoefficient:"1/256",calibration:calibrationResult,natural,
  fourier:{all:all.worst,odd:odd.worst,even:even.worst},minor,smallShape,mediumShape,small:smallResult,
  medium:medium.verify(),capacity:capacity.verify(profile,shape)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));