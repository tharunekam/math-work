"use strict";
const moduleUnderTest=require("./lenstra-class-divisors.js");
function regression(max){const {setup,inverse,divisorsInClass}=moduleUnderTest;let ncase=0,divs=0;function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}for(let n=3;n<=max;n++)for(let s=2;s<n;s++){if(s**3<=n||gcd(n,s)!==1)continue;const ctx=setup(BigInt(n),BigInt(s));for(let r=1;r<s;r++){if(gcd(r,s)!==1)continue;const z=divisorsInClass(ctx,BigInt(r),inverse(BigInt(r),BigInt(s))),expected=[];for(let x=r;x<=n;x+=s)if(n%x===0)expected.push(String(x));if(String(z.divisors)!==String(expected))throw Error(JSON.stringify([n,s,r,z,expected]));ncase++;divs+=expected.length;}}return {ncase,divs};}
const actual=regression(248);
if(actual.ncase!==1093085||actual.divs!==89310)throw Error("regression counts");
console.log(actual);
