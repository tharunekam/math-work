import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const sha=s=>createHash("sha256").update(s).digest("hex");
const meta=JSON.parse(read("manifest.json"));
function body(source){return source.split("\n").filter(line=>!line.startsWith("import ")&&!line.startsWith("#print axioms ")).join("\n").trim().replaceAll("/-!","/-");}
let candidate=read("../../../publication/masked/candidate.lean");
if(sha(candidate)!==meta.original_sha256)throw Error("input proof changed");
for(const [prior,next] of [["../adaptive/GraphMemoData.lean","GraphMemoData.lean"],["../masked/FullMemoCheck.lean","FullMemoCheck.lean"]]){
 const old=body(read(prior));if(candidate.split(old).length!==2)throw Error("ambiguous declaration range");candidate=candidate.replace(old,()=>body(read(next)));
}
if(candidate!==read("candidate.lean")||sha(candidate)!==meta.candidate_sha256||Buffer.byteLength(candidate)!==meta.bytes)throw Error("complete proof changed");
console.log(JSON.stringify(meta));
