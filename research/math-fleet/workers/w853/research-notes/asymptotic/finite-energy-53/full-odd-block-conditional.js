"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const n=+process.argv[2];if(n%2!==1)throw Error("odd order");
let form=fs.readFileSync("weighted-orphan-cut.js","utf8");const needle="for(let orphan=n%2?0:-1;orphan<(n%2?Math.floor(n/2):0);orphan++)";assert(form.includes(needle));
form=form.replace(needle,"for(let orphan=-1;orphan<0;orphan++)").replace("module.exports={verify}","module.exports={verify,approximate}");fs.writeFileSync("weighted-full-odd.js",form);
const A=require("./weighted-full-odd").approximate(n),Z=10n**9n,F=1000001n,G=1000000n,N=BigInt(n);
const caps=[25,35,45,48,50,52,53,54,55],rows=[],central=[];
const profile=require("./natural-profile/profile.json"),shape=require("./interpolation-shape"),raw=require("./permutation-dual-capacity-58");
const base=fs.readFileSync("cutoff-58-block.js","utf8"),tab=/\[\[55,54,1406\].*?\[126,100,1408\]\]/;
assert(tab.test(base));assert(19n**19n*100n**10n>4n*16n**19n*119n**10n);
for(const cap of caps){
 const g=shape.verify(profile,53,cap),encl=raw.bounds(53n,[BigInt(cap),1000n],g);
 let radius=0n;while((radius+1n)*(radius+2n)*1000n<=BigInt(cap)*N*N)radius++;
 let num=0n;for(let i=0;i<n;i++)if(i!==(n-1)/2){const d=BigInt(Math.abs(i-(n-1)/2)),f=d+radius>N-1n?N-1n:d+radius;const h=A[i]*A[(n-1)/2]*f*F*F*encl.vmax2[0];if(h>num)num=h;}
 const denom=N*N*Z*Z*G*G*encl.vmax2[1],small=20n*num<=denom,loss=small?"q(49,400)":"q(1,4)";
 let mod=base.replace(tab,JSON.stringify([[cap,0,0]])).replace('require("./weighted-orphan-cut")','require("./weighted-full-odd")').replace("for(const v of geom.rows){","for(const v of geom.rows.filter(r=>r.order==="+n+")){").replace("div(mul(slope,a2),add(1,slope)));best","div(mul(slope,a2),add(1,slope)),mul(-1,slope,"+loss+"));best").replace('q("1.19315"),worst','q(1),worst').replace('adjustedLower:Number(worst[0]*10000000n/worst[1])/10000000','baseLowerTrillionths:String(worst[0]*1000000000000n/worst[1])');
 assert(mod.includes("mul(-1,slope,"+loss));const file="full-odd-block-"+n+"-"+cap+".js";fs.writeFileSync(file,mod);const out=require("./"+file).verify(profile,shape);let b=BigInt(out.shelves[0].baseLowerTrillionths);if(small&&b>1190000000000n)b=1190000000000n;
 rows.push([cap,String(b)]);central.push([cap,String((num*1000000000n+denom-1n)/denom),small]);
}
console.log(JSON.stringify({n,capUnit:1000,unit:"1000000000000",rows,central}));
