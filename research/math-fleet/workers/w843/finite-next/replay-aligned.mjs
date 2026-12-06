import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {join} from "node:path";

function assembleAligned(rows, plan) {
  const byName=new Map(rows.map(row=>[row.profile.slice(1).join(""),row]));
  const profiles=[...rows];
  for(const {source,target,sign,shift} of plan.translations){
    const sourceRow=byName.get(source);
    const move=n=>sign*n+shift;
    const mod=(x,p)=>(x%p+p)%p;
    const pull=(p,r)=>mod(sign*(r-shift),p);
    function visit(node) {
      if(node.prime) {
        const p=node.prime;
        if(new Set(Array.from({length:p},(_,r)=>pull(p,r))).size!==p)throw Error("non-bijective residue map");
        return {prime:p,children:Array.from({length:p},(_,r)=>visit(node.children[pull(p,r)]))};
      }
      const sites=node.sites.map(([n,w])=>[move(n),w]).sort((a,b)=>a[0]-b[0]);
      if(sites.some(([n,w])=>n<1||n>plan.length||w<1))throw Error("transported leaf outside interval");
      return {type:"weights",sites};
    }
    profiles.push({profile:[0,Number(target[0]),Number(target[1])],tree:visit(sourceRow.tree)});
  }
  profiles.sort((a,b)=>5*(a.profile[1]-b.profile[1])+a.profile[2]-b.profile[2]);
  if(profiles.length!==15)throw Error("incomplete transported partition");
  return {cutoff:plan.cutoff,length:plan.length,profiles};
}

const [compact,planFile,out]=process.argv.slice(2);
const manifest=JSON.parse(readFileSync(join(compact,"aligned-manifest.json")));
const plan=JSON.parse(readFileSync(planFile));
if(plan.cutoff!==manifest.cutoff||plan.length!==manifest.length||!Number.isSafeInteger(plan.cutoff)||!Number.isSafeInteger(plan.length))throw Error("unexpected cutoff");
const rows=manifest.representatives.map(({label,bytes,sha256})=>{
 const raw=readFileSync(join(compact,"profiles",label+".json"));
 if(raw.length!==bytes||createHash("sha256").update(raw).digest("hex")!==sha256)throw Error("source profile differs");
 const row=JSON.parse(raw);if(row.profile.join()!==[0,+label[0],+label[1]].join())throw Error("profile mismatch");
 return row;
});
if(rows.map(x=>x.profile.slice(1).join("")).join()!==plan.representatives.join())throw Error("source partition differs");
const raw=JSON.stringify(assembleAligned(rows,plan))+"\n";
if(Buffer.byteLength(raw)!==manifest.expanded_bytes||createHash("sha256").update(raw).digest("hex")!==manifest.expanded_sha256)throw Error("expanded certificate differs");
writeFileSync(out,raw);
