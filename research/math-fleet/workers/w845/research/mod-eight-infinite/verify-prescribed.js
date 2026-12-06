"use strict";
const fs=require("fs"),{data,missing}=require("./verify-mod-eight");
function verify(seed,tiling,spec){
 const I=data(seed),count=Array(10).fill(0),seen=new Set;
 for(let [d,w]of spec.omitted){if(!Number.isSafeInteger(d)||d<125||d>=10205||!Number.isSafeInteger(w)||w<0||w>9)throw Error("prescription outside period");if(w?d%w!==0:!I.p[d%10080])throw Error("unavailable prescription");let j=w?w-1:9,key=10*d+j;if(seen.has(key))throw Error("duplicate");seen.add(key);count[j]++;}
 if(JSON.stringify(count)!==JSON.stringify(spec.counts_raw_1_to_9_then_target))throw Error("channel counts");I.omit=seen;let next=125,peak=0;
 for(let [a,l]of tiling.path){if(a!==next||l<1||l>48)throw Error("block");let z=missing(a,l,I);if(!z.empty)throw Error("uncovered at "+a);peak=Math.max(peak,z.peak);next+=l;}if(next!==10205)throw Error("end");
 return{blocks:tiling.path.length,total:seen.size,raw:count.slice(0,9).reduce((s,v)=>s+v,0),target:count[9],per_channel:count,peak_binary_nodes:peak};}
if(require.main===module)console.log(JSON.stringify(verify(...process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f,"utf8")))),null,2));
module.exports={verify};