/** Recover the distance-six child if its separate four-way reduction is selected for publication. */
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join,dirname} from "node:path";
import {createHash} from "node:crypto";

const [worker,output]=process.argv.slice(2);
if(!worker||!output)throw Error("expected worker and destination paths");
const read=path=>readFileSync(join(worker,path),"utf8");
const digest=s=>createHash("sha256").update(s).digest("hex");
const meta=JSON.parse(read("checker/shell-stock-packet.json"));
const registered=JSON.parse(read("checker/far-six-child.json"));
const [five,far]=meta.files.map(f=>{
  const src=read(f.source);
  if(digest(src)!==f.sha256)throw Error("whole proof digest changed");
  return src;
});
const group="Erdos64ShellCycles.ShellDistance6";
const body=far.match(/^namespace Erdos64ShellCycles\.ShellDistance6\n[\s\S]*?^end Erdos64ShellCycles\.ShellDistance6$/m);
if(!body||digest(body[0])!==registered.generated_body_sha256)throw Error("distance-six theorem changed");
const i=five.indexOf("namespace Erdos64ShellCycles.ShellDistance5\n");
if(i<0)throw Error("missing shared soundness prefix");
const parent=registered.prerequisite.path.slice("reductions/".length,-5);
const infix="OMA.R_"+parent.replaceAll(".","_");
const head=five.slice(0,i).replace(/^import OMAReductions\.R_[^\n]+/,"import "+infix.replace("OMA.","OMAReductions."))
  .replace("# Distance five between the marked vertices","# Distance six between the marked vertices");
const result=head+body[0]+"\n\ntheorem OMA.solution : "+infix+".H1 := by\n"+
  "  intro V _ G _ a b conn distance cap floor ordinary atA atB near\n"+
  "  exact "+group+".complete G conn distance cap floor ordinary atA atB near\n";
if(digest(result)!==registered.sha256||Buffer.byteLength(result)!==registered.bytes)throw Error("isolated file digest changed");
const path=join(output,registered.path);
mkdirSync(dirname(path),{recursive:true});
writeFileSync(path,result,"utf8");
console.log(JSON.stringify({path:registered.path,sha256:registered.sha256,bytes:registered.bytes,rows:1049}));
