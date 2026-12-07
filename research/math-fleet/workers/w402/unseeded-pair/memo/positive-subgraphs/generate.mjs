import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import path from "node:path";
import {shapeOf,originalTrace,selectSubgraphs} from "./select.mjs";
import {replaySeed} from "./reader.mjs";
import {encodeCertificate} from "./encode.mjs";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const hash=s=>createHash("sha256").update(s).digest("hex");
const input=read("../adaptive/GraphMemoData.lean"),meta=JSON.parse(read("preliminary.json"));
if(hash(input)!=="0f3727c992edf29e416c4b01471d768de54964dea8dd1454f58c8804b69e946a")throw Error("original source bytes changed");
const trace=await originalTrace(input,replaySeed);
const plan=selectSubgraphs(trace,meta.options);
const packed=encodeCertificate(input,trace,plan,shapeOf);
if(plan.kept.length!==meta.first_pass.remaining_nodes)throw Error("independent search size differs");
const replay=await replaySeed(packed.lean,[0,0],{},true);
if(replay.report.nodes!==packed.meta.nodes||replay.report.finalOffset!==packed.meta.expectedOffset||replay.report.copies!==packed.meta.references)throw Error("new graph tape does not close");
const receipt={original_source_sha256:hash(input),options:meta.options,source_sha256:hash(packed.lean),bytes:Buffer.byteLength(packed.lean),...packed.meta,selection:plan.stats,physical:replay.report,tape_sha256:hash([...replay.tape].join(",")),kernel:"pending"};
if(process.argv[2]){
 const out=path.resolve(process.argv[2]);mkdirSync(out,{recursive:true});
 writeFileSync(path.join(out,"GraphMemoData.lean"),packed.lean);
 writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");
}
console.log(JSON.stringify(receipt));
