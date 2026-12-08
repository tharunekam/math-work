'use strict';
const fs=require("node:fs"),path=require("node:path");
const [dir,first,last,out]=process.argv.slice(2);
const files=fs.readdirSync(dir,{recursive:true}).filter(x=>path.basename(x).startsWith("shard-")&&x.endsWith(".json"));
const shards=files.map(x=>JSON.parse(fs.readFileSync(path.join(dir,x)))).sort((a,b)=>a.lo-b.lo);
const total={low:Number(first),high:Number(last),prime_roots:0,all_distinct_eligible_inputs:0,witnesses:0,triple_witnesses_in_preceding_gap:[0,0,0,0],max_distance:0,first_at_max:[],shards:[],source:null};
let cursor=total.low;
for(const sh of shards){
 if(sh.lo!==cursor||!sh.source)throw Error("gap or missing source");
 if(!total.source)total.source=sh.source;if(sh.source!==total.source)throw Error("inconsistent source");
 for(const r of sh.records){if(r.low!==cursor||r.high<r.low||r.exit!==0||r.witnesses!==3*r.all_distinct_eligible_inputs)throw Error("bad subrange");
   cursor=r.high+1;total.prime_roots+=r.root_count;total.all_distinct_eligible_inputs+=r.all_distinct_eligible_inputs;total.witnesses+=r.witnesses;
   r.triple_witnesses_in_preceding_gap.forEach((n,i)=>total.triple_witnesses_in_preceding_gap[i]+=n);
   if(r.max_distance>total.max_distance){total.max_distance=r.max_distance;total.first_at_max=r.first_at_max}
 }if(sh.hi!==cursor-1)throw Error("shard end");total.shards.push([sh.lo,sh.hi,sh.records.length]);
}
if(cursor!==total.high+1||total.witnesses!==3*total.all_distinct_eligible_inputs)throw Error("incomplete");
console.log(JSON.stringify(total));fs.writeFileSync(out,JSON.stringify(total,null,2)+"\n");
