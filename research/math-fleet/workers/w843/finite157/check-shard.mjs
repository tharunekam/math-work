import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,readdirSync} from "node:fs";
import {join} from "node:path";
import {checkPiece} from "../finite149/check-piece.mjs";

const [directory,shardArg,shardsArg]=process.argv.slice(2);
const shard=Number(shardArg),shards=Number(shardsArg);
const plan=JSON.parse(readFileSync(new URL("plan-eleven.json",import.meta.url),"utf8"));
if(!Number.isInteger(shard)||!Number.isInteger(shards)||shard<0||shard>=shards)throw Error("incorrect partition");
const required=plan.representatives.filter((_,i)=>i%shards===shard);
const present=new Set(readdirSync(directory));
const ledger={cutoff:157,width:476,shard,shards,required,certificates:{},missing:[]};
for(const label of required){
  const filename=label+".json";
  if(!present.has(filename)){ledger.missing.push(label);continue;}
  const raw=readFileSync(join(directory,filename));
  const result=checkPiece(JSON.parse(raw),157,476);
  if(result.fixed_residues.slice(1).join("-")!==label)throw Error("wrong source class "+label);
  ledger.certificates[label]={sha256:createHash("sha256").update(raw).digest("hex"), ...result.proof};
}
writeFileSync(join(directory,"independent.json"),JSON.stringify(ledger,null,2)+"\n");
console.log("CUTOFF157_INDEPENDENT", JSON.stringify({required:required.length,verified:Object.keys(ledger.certificates).length,missing:ledger.missing}));
if(ledger.missing.length)process.exitCode=1;
