import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {gzipSync} from "node:zlib";
import {createHash} from "node:crypto";
import {encode16,admissible} from "./formula.mjs";
import {recordChoices} from "./decision-trace/record-choices.mjs";
import {verifyRUP} from "./check-rup.mjs";
const method=process.argv[2]??"sample";
const out=fileURLToPath(new URL("./", import.meta.url)), original=encode16(), words=admissible(), t=Date.now();
const trace=JSON.parse(fs.readFileSync(out+"refined-core-verification.json"));
const selection=Buffer.from(trace.at(-1).output.selection_little_endian_hex,"hex");
const clauses=original.clauses.filter((_,i)=>selection[i>>3]&(1<<(i%8)));
if(clauses.length!==9538) throw Error("Invalid authenticated selection");
const vars=Array.from({length:14},(_,i)=>original.ids.get("o"+[i,i+1,i+2].join(",")));
const results=[], choices=[];
const ids=method==="all"?Array.from({length:990},(_,i)=>i):Array.from({length:30},(_,i)=>Math.floor(i*989/29));
for(const j of ids) {
  const units=vars.map((v,i)=>words[j]>>i&1?v:-v);
  const b=[];
  const r=recordChoices(original.vars,clauses,units,x=>b.push(x),60000,17+j);
  if(r.unsat!==true) throw new Error("Case "+j+" did not certify");
  const propagated=verifyRUP(original.vars,clauses,units,r.proof);
  choices.push(b);
  results.push({j,word:words[j],decisions:b.length,conflicts:r.conflicts,propagated});
}
const segments=choices.map(bs=>{const buf=Buffer.alloc(bs.length*2);bs.forEach((x,i)=>buf.writeInt16LE(x,i*2));return buf});
const combined=Buffer.concat(segments),prefix=out+"reduced-"+method;
fs.writeFileSync(prefix+".i16le.gz",gzipSync(combined,{level:9}));
const receipt={clauses:clauses.length,vars:original.vars,cases:results.length,
  total_conflicts:results.reduce((s,r)=>s+r.conflicts,0),total_decisions:combined.length/2,
  propagated:results.reduce((s,r)=>s+r.propagated,0),source_sha256:createHash("sha256").update(combined).digest("hex"),results,seconds:(Date.now()-t)/1000};
fs.writeFileSync(prefix+".json",JSON.stringify(receipt)+"\n");
const {results:ignored,...summary}=receipt;console.log(summary);
