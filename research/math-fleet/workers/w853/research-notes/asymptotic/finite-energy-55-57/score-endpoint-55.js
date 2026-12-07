"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const a=fs.readFileSync("medium-55-56.js","utf8"),needle=" return {gain,independent,headSlope";
assert(a.split(needle).length===2);
const inner=`function scoreEndpoint(raw,joint){
 const g=max(oldGain,sub(raw,div(b2,mul(kappa,low))));
 const independentPart=down(mul(normalized,explow(mul(low,sub(g,q(1,256))),5)));
 const r=add(sub(sub(baseAdj,errAdj),div(b2,kappa)),mul(sub(joint,q(1,256)),le(0,sub(joint,q(1,256)))?low:high));
 return max(independentPart,down(add(normalized,mul(floor,r))));
 }
 return {scoreEndpoint,gain,independent,headSlope`;
fs.writeFileSync("score-medium-55.js",a.replace(needle,inner));
