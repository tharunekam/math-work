import { catalogue } from "./audit.mjs";
import { readFileSync } from "node:fs";
const delta=catalogue().map(x=>Math.floor(x/2**19)), counts=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,26,42,74,90,106,122,202,330,458,586,714,842,970,1226,1610];
let checks=0,updates=0,toggles=0;
function first(x,T){for(let t=0;t<=T;t++){
  if((t&1)&&!(x&1n))return t;
  x=(x>>1n)^(x|(x<<1n)|BigInt(t&1));updates++;
}return null;}
for(const q of counts){const T=7*q+delta[q%1024];let core=0n;
  for(let i=0;i<q;i++)core|=1n<<BigInt(7*i);
  for(let tail=0;tail<32;tail++){
    const s=core|(BigInt(tail)<<BigInt(T+1));
    if(first(s,T)!==T||first(s|(1n<<BigInt(T)),T)!==null)throw Error("Endpoint transfer failed");
    checks+=2;toggles++;
  }
}
const text=JSON.stringify({western_seeds:checks,row_updates:updates,endpoint_toggles:toggles,spike_counts:counts,
  uniform_width:18,sharp_case:{spikes:202,added_depth:1431,no_hit_through:1431}},null,2)+"\n";
if(process.argv[2]){if(readFileSync(process.argv[2],"utf8").replaceAll("\r\n","\n")!==text)throw Error("Receipt differs");}
else process.stdout.write(text);
