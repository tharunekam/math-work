import {readFileSync} from "node:fs";
import {macroCatalogue} from "./glue-pinwheels.mjs";
import {restrictCatalogue,closeRectangles} from "./rectangle-closure.mjs";
import {minimumPartitions,packAffineClasses} from "./macro-partitions.mjs";
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
const rays=read("./interval-rays.json").families.concat(read("./expanded-rays.json").additionalFamilies);
const base=macroCatalogue(rays,52,222);
let partitions=0,visits=0;
for(const e of read("./minimum-partition-results.json").minimumTests){
  const mask=BigInt("0x"+e.id),c=restrictCatalogue(base,mask,e.side);
  closeRectangles(c,e.side);
  const p=minimumPartitions(c,mask);
  if(p.minimum!==e.minimum||p.out.length!==e.cases.length)throw Error("partition mismatch "+e.id);
  const saved=new Map(e.cases.map(q=>[q.ids.slice().sort().join(","),q.nodes]));
  for(const ids of p.out){
    const key=ids.slice().sort().join(","),budget=saved.get(key);
    if(!budget)throw Error("unexpected partition");
    const q=packAffineClasses(e.side,ids.map(id=>p.classes.get(id).sizes),budget);
    if(q.status!=="exhausted"||q.nodes!==budget)throw Error("geometry mismatch "+key);
    partitions++;visits+=q.nodes;
  }
}
console.log(JSON.stringify({partitions,visits}));
