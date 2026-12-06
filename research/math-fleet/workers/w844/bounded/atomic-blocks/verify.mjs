import {readFileSync} from "node:fs";
import {measure} from "../../alternative/middle-slices/joined-slices.mjs";
const rows=JSON.parse(readFileSync(new URL("./blocks.json",import.meta.url),"utf8"));
const input=[...rows.first,...rows.second].map(([a,delta])=>({end:a+rows.width,length:rows.width,blocks:1,delta}));
const matched=measure(4,input,0,input.length,true);
const all=JSON.parse(readFileSync(new URL("../../alternative/middle-slices/checkpoints.json",import.meta.url),"utf8"))[4].slice(0,61);
let start=0,pos=0;
for(const {end,delta} of all){let total=0;while(start<end){total+=matched[pos++].delta;start+=rows.width;}if(start!==end||total!==delta)throw Error("Original checksum: "+end);}
if(pos!==800||rows.first.length!==144||rows.second.length!==656)throw Error("Incomplete coverage");
console.log(JSON.stringify({blocks:pos,width:rows.width,original_checks:all.length}));
