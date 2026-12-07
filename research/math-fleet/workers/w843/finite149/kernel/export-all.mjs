import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {renderPhase} from "./export-phase.mjs";
import {alignmentSeven} from "./export-upper.mjs";
import {checkPiece} from "../check-piece.mjs";

export function fullFinite(primes, witness, seven, eleven, certificates, selection=seven.representatives) {
  const cutoff=witness.cutoff;
  const files={},audit={},used=new Set(),wanted=new Set(selection),coverage={};
  if(wanted.size!==selection.length||selection.some(k=>!seven.representatives.includes(k)))throw Error("unexpected seven-residue class");
  function merge(name,source,names) {
    if (Object.hasOwn(files,name)) {
      if (source!==files[name]||JSON.stringify(audit[name])!==JSON.stringify(names))throw Error("inconsistent shared declaration "+name);
      return;
    }
    files[name]=source;audit[name]=names;
  }
  for (const key of selection) {
    const phase=[0,...key.split("-").map(Number)];
    const rendered=renderPhase(primes,eleven,certificates,phase);
    for (const [name,source]of Object.entries(rendered.files))merge(name,source,rendered.audit[name]);
    for (const label of rendered.required_sources)used.add(label);
    coverage[key]={final:rendered.final,required:[...new Set(rendered.required_sources)]};
  }
  if(wanted.size===seven.representatives.length) {
    if(used.size!==eleven.representatives.length||eleven.representatives.some(k=>!used.has(k)))throw Error("a source class is unused or missing");
    const align=alignmentSeven(seven,witness);
    for (const [name,source]of Object.entries(align.files)){const module=name.slice(0,-5);merge(module,source,align.contract[module]);}
    const sourceNames=seven.representatives.map(k=>"blocked_0_"+k.replaceAll("-","_"));
    const fineRoots=seven.representatives.map(k=>coverage[k].final);
    const final=["prelude","import SevenCases"+cutoff,...fineRoots.map(k=>"import "+k),"",
      "namespace Fleet687.Exact"+cutoff,"","open Fleet687.Weighted","",
      "theorem even_obstruction : BlockedFromPrimes spec [(2,0)] :=",
      "  even_of_sources",...sourceNames.map(k=>"    "+k),"",
      "#print axioms even_obstruction","","end Fleet687.Exact"+cutoff,""].join("\n");
    merge("Even"+cutoff,final,["Fleet687.Exact"+cutoff+".even_obstruction"]);
  }
  return {files,audit,coverage,used:[...used],complete:!!files["Even"+cutoff]};
}
if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const destination=process.argv[2];
  if (!destination) throw new Error("expected destination and optional comma-separated source labels");
  const read=file=>readFileSync(new URL("../"+file,import.meta.url));
  const witness=JSON.parse(read("witness149.json"));
  const seven=JSON.parse(read("plan-seven.json"));
  const eleven=JSON.parse(read("plan-eleven.json"));
  const known=JSON.parse(read("sealed.json"));
  const certificates={};
  for (const [label,record]of Object.entries(known)){
    const data=read(record.file);
    if(createHash("sha256").update(data).digest("hex")!==record.sha256)throw new Error("changed numerical certificate "+label);
    const cert=JSON.parse(data),receipt=checkPiece(cert);
    if(receipt.fixed_residues.slice(1).join("-")!==label)throw new Error("incorrect numerical certificate name "+label);
    certificates[label]=cert;
  }
  const result=fullFinite(witness.primes,witness,seven,eleven,certificates,process.argv[3]?.split(",")??seven.representatives);
  const audit={
    WeightedCover:["leafOK_of_bucketOK","blockedFromPrimes_of_leaf","blockedFromPrimes_of_all_residues"].map(n=>"Fleet687.Weighted."+n),
    Transport:["Fleet687.Weighted.blocked_of_transport"], ...result.audit
  };
  const files={WeightedCover:read("../finite-next/WeightedCover.lean"),Transport:read("../finite-next/Transport.lean"),...result.files};
  if(result.complete){
    files.Bounds149=read("kernel/Bounds149.lean");
    audit.Bounds149=["coversFromPrimes_flip","no_cover_of_even_profile","integer_cover","cover_lower","not_cover_upper","cover_iff","exact_of_even"].map(n=>"Fleet687.Bounds149."+n);
    files.Exact149=[
      "import Bounds149","import Even149","","namespace Fleet687.Exact149","",
      "theorem exact_on_interval {x : ℕ} (lower : 149 ≤ x) (upper : x ≤ 150) : Erdos687.Y x = 431 :=",
      "  Fleet687.Bounds149.exact_of_even even_obstruction lower upper","",
      "#print axioms exact_on_interval","","end Fleet687.Exact149",""
    ].join("\n");
    audit.Exact149=["Fleet687.Exact149.exact_on_interval"];
  }
  const modules=Object.keys(files),declarations=modules.flatMap(k=>audit[k]);
  if(new Set(declarations).size!==declarations.length)throw new Error("duplicate theorem in the ordinary-kernel audit");
  for(const module of modules){
    const source=Buffer.from(files[module]).toString("utf8");
    const own=source.split("\n").filter(line=>line.startsWith("import ")).map(line=>line.slice(7)).filter(m=>Object.hasOwn(files,m));
    if(own.some(m=>modules.indexOf(m)>=modules.indexOf(module)))throw new Error("local import order failure at "+module);
  }
  mkdirSync(destination,{recursive:true});
  for(const name of modules)writeFileSync(join(destination,name+".lean"),files[name]);
  writeFileSync(join(destination,"modules.txt"),modules.join("\n")+"\n");
  writeFileSync(join(destination,"declarations.json"),JSON.stringify(audit,null,2)+"\n");
  const receipt={complete_sources:result.complete,required_seven:seven.representatives,generated_seven:Object.keys(result.coverage),used_eleven:result.used,
    coverage:result.coverage,modules:modules.length,exports:declarations.length,source_sha256:Object.fromEntries(modules.map(n=>[n,createHash("sha256").update(files[n]).digest("hex")])),kernel_verdict:null};
  writeFileSync(join(destination,"assembly.json"),JSON.stringify(receipt,null,2)+"\n");
  console.log(JSON.stringify({modules:modules.length,exports:declarations.length,complete_sources:result.complete}));
}
