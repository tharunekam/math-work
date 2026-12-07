import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import path from "node:path";

const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),"../../..");
const read=rel=>readFileSync(path.join(root,rel),"utf8");
const sha=source=>createHash("sha256").update(source).digest("hex");
const meta=JSON.parse(read("unseeded-pair/memo/interior/manifest.json"));
function body(source) {
  return source.split("\n").filter(line=>!line.startsWith("import ")&&!line.startsWith("#print axioms ")).join("\n").trim().replaceAll("/-!","/-");
}
const prev=read(meta.original_source),original=read(meta.original_module.path),revised=read(meta.refined_module.path);
if(sha(prev)!==meta.original_sha256||sha(original)!==meta.original_module.sha256||sha(revised)!==meta.refined_module.sha256)throw Error("source identity differs");
if(prev.split(body(original)).length!==2)throw Error("original source range is ambiguous");
const assembled=prev.replace(body(original),()=>body(revised));
if(Buffer.byteLength(assembled)!==meta.bytes||sha(assembled)!==meta.sha256||assembled!==read("unseeded-pair/memo/interior/candidate.lean"))throw Error("registered proof differs");
if(assembled.slice(assembled.lastIndexOf("theorem OMA.solution"))!==prev.slice(prev.lastIndexOf("theorem OMA.solution")))throw Error("public theorem differs");
console.log(JSON.stringify({file:meta.registered_path,sha256:sha(assembled),bytes:Buffer.byteLength(assembled),ordinary_kernel:meta.kernel_status,canonical_verdict:meta.registered_checker_status}));
