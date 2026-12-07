import {buildCentralFormula,verifyCentral} from "../capacity/crossing_window.mjs";
import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";

function renderCoverage(formula,pageSize=256) {
  const {width,leftMinimum,rightMinimum,capacities,tags,rows}=formula;
  const files={};
  const groups=[];
  for(let i=2*width;i<tags.length;i++) {
    const [right,kind,length,k]=tags[i];
    if(kind!=="threshold") throw Error("Unexpected counter atom");
    if(k===1) groups.push({start:i,end:i+1,right,length});
    else {
      const g=groups.at(-1);
      if(g.right!==right||g.length!==length||k!==i-g.start+1) throw Error("Counter order mismatch");
      g.end=i+1;
    }
  }
  function tree(data) {
    if(data.length===1) return data[0];
    const middle=Math.floor(data.length/2);
    return {split:data[middle].start,lt:tree(data.slice(0,middle)),ge:tree(data.slice(middle))};
  }
  const encoding=tree(groups);
  function tag(i) {
    if(i<width) return [false,"point",i];
    if(i<2*width) return [true,"point",i-width];
    if(i>=tags.length) return [false,"point",0];
    let t=encoding;
    while(t.split!==undefined)t=i<t.split?t.lt:t.ge;
    return [t.right,"threshold",t.length,i-t.start+1];
  }
  for(let i=0;i<tags.length;i++)
    if(JSON.stringify(tag(i))!==JSON.stringify(tags[i]))throw Error("Tag inverse mismatch at "+i);
  function tagExpr(t,indent) {
    if(t.split===undefined) return "("+t.right+", .threshold "+t.length+" (i-"+t.start+"+1))";
    const left=tagExpr(t.lt,indent+"  "),right=tagExpr(t.ge,indent+"  ");
    return "if i < "+t.split+" then\n"+indent+"  "+left+"\n"+indent+"else\n"+indent+"  "+right;
  }
  const ns="Erdos142Interval90.WindowFormula";
  const pre="open FourTermInterval FourTermInterval.Capped Std.Sat\n";
  const parameters="capacities "+width+" "+leftMinimum+" "+rightMinimum+" tags";
  files.WindowAtomMap=[
    "import WindowCertificate","", "namespace "+ns,pre,
    "def capacities : List Nat := ["+capacities.join(", ")+"]","",
    "def tags (i : Nat) : OpposedCNF.Atom :=",
    "  if i < "+width+" then (false, .point i)",
    "  else if i < "+(2*width)+" then (true, .point (i-"+width+"))",
    "  else if i < "+tags.length+" then","    "+tagExpr(encoding,"    "),
    "  else (false, .point 0)","","end "+ns,""
  ].join("\n");
  function origin(o) {
    if(o[0]==="central") return ".crossing "+o.slice(1).join(" ");
    if(o[0]==="capacity"||o[0]==="long_half") return ".previous (.capacity "+o.slice(1).join(" ")+")";
    if(o[0]!=="base") throw Error("Invalid origin "+o);
    if(o[1]==="crossing")return ".previous (.base (.crossing "+o[2]+" "+o[3]+"))";
    if(o[1]!=="half") throw Error("Unexpected subproblem "+o);
    const [right,kind,a,b,gate]=o.slice(2);
    const local=kind==="target"?".target":kind==="progression"?
      "(.progression "+a+" "+b+")":kind==="counter"?
      "(.counter "+a+" "+b+" ."+gate+")":undefined;
    if(!local)throw Error("Undefined half origin "+o);
    return ".previous (.base (.half "+right+" "+local+"))";
  }
  const decoded=[];
  const names=[];
  for(let start=0;start<rows.length;start+=pageSize) {
    const name="WindowPage"+String(names.length).padStart(3,"0");
    names.push(name);
    const entries=rows.slice(start,start+pageSize).map(({origin:o,clause})=>{
      const lits=clause.map(x=>[Math.abs(x)-1,x>0]);
      decoded.push(lits.map(([i,s])=>s?i+1:-(i+1)));
      return "  ("+origin(o)+", ["+lits.map(([i,s])=>"("+i+", "+s+")").join(", ")+"])";
    });
    files[name]=[
      "import WindowAtomMap","","namespace "+ns+"."+name,pre,
      "def entries : List WindowCertificate.Entry := [",entries.join(",\n")+"]","",
      "def rows : List (CNF.Clause Nat) := entries.map Prod.snd","",
      "set_option maxHeartbeats 0 in","set_option maxRecDepth 200000 in",
      "theorem covered : WindowCertificate.Valid "+parameters+" rows :=",
      "  WindowCertificate.page entries (by decide +kernel)","",
      "end "+ns+"."+name,""
    ].join("\n");
  }
  const roundTrip="p cnf "+tags.length+" "+decoded.length+"\n"+
    decoded.map(row=>row.join(" ")+" 0\n").join("");
  if(roundTrip!==formula.dimacs) throw Error("Page literal round trip failed");
  const lines=[...names.map(s=>"import "+s),"","namespace "+ns,pre];
  let leaves=names.map(s=>[s+".rows",s+".covered"]);
  let serial=0;
  while(leaves.length>1) {
    const next=[];
    for(let i=0;i<leaves.length;i+=2){
      if(i+1===leaves.length){next.push(leaves[i]);continue;}
      const id=String(serial++).padStart(3,"0"),a=leaves[i],b=leaves[i+1];
      lines.push("private def rows"+id+" : List (CNF.Clause Nat) := "+a[0]+" ++ "+b[0],
      "private theorem covered"+id+" : WindowCertificate.Valid "+parameters+" rows"+id+" :=",
      "  WindowCertificate.append "+a[1]+" "+b[1],"");
      next.push(["rows"+id,"covered"+id]);
    }
    leaves=next;
  }
  lines.push("def rows : List (CNF.Clause Nat) := "+leaves[0][0],
    "def formula : CNF Nat := ⟨rows.toArray⟩","",
    "theorem coverage : WindowCertificate.Valid "+parameters+" rows := "+leaves[0][1],"",
    "theorem exclusion (known : CapsValid capacities) (refuted : formula.Unsat)",
    "    {s : Nat → Bool} (free : Free s "+(width*2)+")",
    "    (left : "+leftMinimum+" ≤ count s 0 "+width+") (right : "+rightMinimum+" ≤ count s "+width+" "+width+") : False :=",
    "  WindowCertificate.exclude known coverage refuted free left right","",
    "#print axioms coverage","#print axioms exclusion","end "+ns,"");
  files.WindowFormula=lines.join("\n");
  return {files,pages:names,rows:decoded.length,tags:tags.length};
}

const [directory]=process.argv.slice(2);
if(!directory)throw Error("Supply the generated source directory");
const stock=JSON.parse(readFileSync(new URL("../../../checker/forward-capacities-45.json",import.meta.url),"utf8"));
const cnf=buildCentralFormula(45,21,20,stock.capacities);
verifyCentral(cnf);
const sha256=text=>createHash("sha256").update(text).digest("hex");
assert.equal(sha256(cnf.dimacs),"80a9c0daecc9284241dbf8a0d21e0f21c133a86e76ff0a554cd5addbba96e58b");
const output=renderCoverage(cnf);
const files=Object.fromEntries(Object.entries(output.files).map(([name,source])=>[
  name,{sha256:sha256(source),bytes:Buffer.byteLength(source)}]));
const manifest={files,pages:output.pages.length,rows:output.rows,tags:output.tags,
  source_bytes:Object.values(files).reduce((a,x)=>a+x.bytes,0),
  largest_source:Math.max(...Object.values(files).map(x=>x.bytes))};
assert.deepEqual(manifest,JSON.parse(readFileSync(new URL("./sources.json",import.meta.url),"utf8")));
mkdirSync(directory,{recursive:true});
for(const [name,source] of Object.entries(output.files))writeFileSync(join(directory,name+".lean"),source);
console.log(JSON.stringify({...manifest,files:Object.keys(files).length,formula_sha256:sha256(cnf.dimacs)}));
