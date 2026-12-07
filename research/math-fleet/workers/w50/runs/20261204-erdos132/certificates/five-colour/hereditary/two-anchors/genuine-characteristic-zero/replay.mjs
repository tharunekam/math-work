import fs from "node:fs";import {createHash} from "node:crypto";import {verify} from "./signed_bezout.mjs";
const get=u=>fs.readFileSync(new URL(u,import.meta.url),"utf8"),sha=s=>createHash("sha256").update(s).digest("hex");
const receipt=JSON.parse(get('./receipt.json')),source=get('./signed_bezout.mjs'),table=get('../fourth-site-resultants/fourth-sites.json');
if(sha(source)!==receipt.source_sha256||sha(table)!==receipt.word_table_sha256)throw Error("source / input digest mismatch");
const arities=JSON.parse(table).arities;
for(const a of arities.filter(q=>process.argv.length===2||+process.argv[2]===q.m)){
  const m=a.m,L=m+(m>>1),records=[];
  for(let n=0;n<L*L;n++){const v=parseInt(a.hex.slice(2*n,2*n+2),16),site=(v&15)-4;if(site>=0)records.push([m,Math.floor(n/L),n%L,a.primes[v>>7],site,(v>>4)&7]);}
  const raw=[],want=receipt.rows.find(w=>w.m===m);let proven=0,bytes=0,max=0;
  for(let begin=0;begin<records.length;begin+=12){const part=records.slice(begin,begin+12);for(const p of [...new Set(part.map(q=>q[3]))]){
    const {reports}=verify(m,part.filter(q=>q[3]===p),p);for(const r of reports){const s=JSON.stringify(r);raw.push(sha(s));bytes+=s.length;proven+=r.witnesses.length;for(const v of r.witnesses)max=Math.max(max,v.c.length);}
  }}
  if(sha(raw.join("\n")+"\n")!==want.transcript_sha||raw.length!==want.rows||proven!==want.proven||bytes!==want.bytes||max!==want.max_digit)throw Error("inconsistent signed characteristic-zero transcript at "+m);
  console.log("order",m,"rows",raw.length,"exact Bezout certificates",proven,"verified serialized bytes",bytes);
}
