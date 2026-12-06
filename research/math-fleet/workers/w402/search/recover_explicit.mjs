import { readFileSync,writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { restoreTables } from "./audit_packed_source.mjs";
import { changePositions } from "./direct_positions.mjs";
import { auditSubset } from "./audit_subset_source.mjs";

const [op,input,distanceText,originalPath,manifestPath]=process.argv.slice(2);
const distance=Number(distanceText), ns="Erdos64BoundedCycles.LocalDistance"+distance;
const full=readFileSync(input,"utf8"),start=full.indexOf("namespace "+ns+"\n"),end="end "+ns+"\n";
const stop=full.indexOf(end,start);
if(start<0||stop<start)throw Error("numerical namespace missing");
const section=full.slice(start,stop+end.length);
const wrap=body=>"import "+(distance===4?"PairedCore4":"PairedCore")+"\n\n"+body.trim()+"\n\n#print axioms "+ns+".complete\n";
const restored=restoreTables(wrap(section),distance);
if(op==="original") {
  writeFileSync(originalPath,restored.source,"utf8");
} else if(op==="audit") {
  const inputMeta=JSON.parse(readFileSync(manifestPath,"utf8")).numerical_sources.find(x=>x.distance===distance);
  if(!inputMeta)throw Error("distance metadata missing");
  const constructor=distance===4?"sharedAutomaticActions":"sharedRanklessActions";
  const phrase=constructor+" i r.pivot r.neighborhoods r.matrix r.seen";
  if(restored.source.split(phrase).length!==2)throw Error("matrix parameter was not present exactly once");
  const ordinary=restored.source.replace(phrase,phrase.replace(" r.matrix",""));
  const converted=changePositions(ordinary,false);
  const expected=readFileSync(originalPath,"utf8");
  if(converted.source!==expected||createHash("sha256").update(expected,"utf8").digest("hex")!==inputMeta.original_sha256)
    throw Error("upstream numerical module failed exact backward comparison");
  const audit=auditSubset(expected,distance,{checkMaskActions:true});
  process.stdout.write(JSON.stringify({distance,restored_exact_source:true,packed_tables:restored.tables,...audit})+"\n");
} else {
  throw Error("expected original or audit mode");
}
