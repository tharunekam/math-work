"use strict";
const fs = require("node:fs");
const path = require("node:path");
const {verify} = require("./certify.cjs");
const stem = "MathFleet.W406.ForestPrimes.";
const ns = "MathFleet.W406.IndexedPrimeTable";
function midpoint(lo, hi) { return lo + Math.floor((hi-lo)/2); }
function joinExpressions(names) {
  if(names.length===1)return names[0];
  const k = midpoint(0,names.length);
  return "(covers_join "+joinExpressions(names.slice(0,k))+" "+joinExpressions(names.slice(k))+")";
}
function render(decoded) {
  const {rows,targets}=decoded;
  if(!rows.length || !targets.length)throw Error("Empty certificate corpus");
  const indexed = new Map(rows.map((r,i)=>[r.n,i]));
  const marked = new Set(targets);
  if([...marked].some(n=>!indexed.has(BigInt(n))))throw Error("Unknown target");
  const groupSize=32, groupsPerModule=8;
  const groups=[];
  for(let start=0;start<rows.length;start+=groupSize)groups.push(rows.slice(start,start+groupSize));
  const files=new Map();
  const header=imports=>"module\n"+imports.map(x=>"public import "+stem+x).join("\n")+"\n@[expose] public section\nnamespace "+ns+".ForestCorpus\nopen "+ns+"\n";
  const footer="end "+ns+".ForestCorpus\n";
  function blockTree(lo,hi) {
    if(hi===lo+1)return "block"+lo;
    const mid=midpoint(lo,hi);
    return "if g < "+mid+" then ("+blockTree(lo,mid)+") else ("+blockTree(mid,hi)+")";
  }
  const blocks=groups.map((group,k)=>{
    const leanRow=(r,at)=>{
      const ids=r.fs.map(p=>indexed.get(p));
      if(ids.some(i=>i===undefined||i>=k*groupSize+at))throw Error("Invalid factor ordering");
      return "⟨"+r.n+","+r.w+",["+ids.join(",")+"],["+[...new Set(ids)].join(",")+"]⟩";
    };
    return "private def block"+k+" : Array Row := #[\n  "+group.map(leanRow).join(",\n  ")+"]\n";
  });
  const masks=groups.map(group=>group.reduce((a,r,i)=>marked.has(String(r.n))?a+(1n<<BigInt(i)):a,0n));
  const data=header(["IndexedPrimeTable"])+blocks.join("\n")+
    "\nprivate def blockAt (g : Nat) : Array Row :=\n  "+blockTree(0,groups.length)+"\n"+
    "def table (i : Nat) : Row := ((blockAt (i / 32))[i % 32]?).getD ⟨0,0,[],[]⟩\n"+
    "private def masks : Array Nat := #["+masks.join(",")+"]\n"+
    "def required : List Nat := ((List.range "+rows.length+").filter (fun i => Nat.testBit ((masks[i/32]?).getD 0) (i%32))).map (fun i => (table i).n)\n"+footer;
  files.set("Data",data);
  const names=[];
  for(let g=0;g<groups.length;g+=groupsPerModule){
    const moduleName="Block"+String(g/groupsPerModule).padStart(3,"0");
    const chunk=groups.slice(g,g+groupsPerModule);
    const covers=[];
    let body=header(["Data"])+"set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n";
    for(let k=g;k<g+chunk.length;k++){
      const start=k*groupSize, size=groups[k].length, end=start+size;
      body+="private noncomputable def checked"+k+" : PLift ((List.range "+size+").all (fun j => rowOK table ("+start+"+j)) = true) := ⟨by decide +kernel⟩\n";
      body+="private theorem cover"+k+" : Covers table "+start+" "+end+" := covers_of_checked (table := table) (start := "+start+") (size := "+size+") checked"+k+".down\n";
      covers.push("cover"+k);
    }
    const name="covers"+moduleName;
    const end=Math.min((g+chunk.length)*groupSize,rows.length);
    body+="theorem "+name+" : Covers table "+g*groupSize+" "+end+" := "+joinExpressions(covers)+"\n";
    files.set(moduleName,body+footer);
    names.push([moduleName,name]);
  }
  let all=header(names.map(([m])=>m));
  all+="theorem all_rows : Covers table 0 "+rows.length+" := "+joinExpressions(names.map(([,n])=>n))+"\n";
  all+="theorem required_prime {p : Nat} (hp : p ∈ required) : p.Prime := by\n"+
    "  obtain ⟨i,member,rfl⟩ := List.mem_map.mp hp\n"+
    "  have bound : i < "+rows.length+" := List.mem_range.mp (List.mem_filter.mp member).1\n"+
    "  exact prime_at (table := table) (size := "+rows.length+") (fun j hj => all_rows j (Nat.zero_le _) hj) i bound\n\n"+
    "#print axioms required_prime\n"+footer;
  files.set("All",all);
  return files;
}
module.exports={render};
if(require.main===module){
  const [input,out]=process.argv.slice(2);
  if(!input||!out)throw Error("Use render_indexed.cjs <complete.b64> <new-module-directory>");
  const table=verify(Buffer.from(fs.readFileSync(input,"ascii").trim(),"base64"));
  const modules=render(table);
  fs.mkdirSync(out,{recursive:true});
  fs.copyFileSync(path.join(__dirname,"IndexedPrimeTable.lean"),path.join(out,"IndexedPrimeTable.lean"),fs.constants.COPYFILE_EXCL);
  for(const [name,source] of modules)fs.writeFileSync(path.join(out,name+".lean"),source,{flag:"wx"});
  console.log(JSON.stringify({rows:table.rows.length,goals:table.targets.length,modules:modules.size+1}));
}
