"use strict";
const fs=require("node:fs");
const n=+process.argv[2],input=fs.readFileSync("cutoff-58-block.js","utf8"),caps=[25,35,45,48,50,52,53,54,55];
const tab=caps.map(cap=>[cap,0,0]),check=(s,t)=>{if(!s.includes(t))throw Error(t);};
const re=/\[\[55,54,1406\].*?\[126,100,1408\]\]/;if(!re.test(input))throw Error("block template");
let s=input.replace(re,JSON.stringify(tab)).replace("for(const v of geom.rows){","for(const v of geom.rows.filter(v=>v.order==="+n+")){").replace('q("1.19320"),worst','q(1),worst').replace('adjustedLower:Number(worst[0]*10000000n/worst[1])/10000000','baseLowerTrillionths:String(worst[0]*1000000000000n/worst[1])');check(s,"baseLowerTrillionths");check(s,"v.order==="+n);
const prefix="block-no-capacity-"+n;fs.writeFileSync(prefix+".js",s);const o=require("./"+prefix).verify(require("./natural-profile/profile.json"),require("./interpolation-shape"));console.log(JSON.stringify({n,capUnit:1000,unit:"1000000000000",rows:o.shelves.map(r=>[r.cap,r.baseLowerTrillionths])}));
