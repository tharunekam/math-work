import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {fullFinite} from "../../finite149/kernel/export-all.mjs";
import {checkPiece} from "../../finite149/check-piece.mjs";

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const destination=process.argv[2];
  if (!destination) throw new Error("expected destination and optional comma-separated source labels");
  const read=file=>readFileSync(new URL("../"+file,import.meta.url));
  const witness=JSON.parse(read("witness157.json"));
  const seven=JSON.parse(read("plan-seven.json"));
  const eleven=JSON.parse(read("plan-eleven.json"));
  const root=process.argv[3];
  if (!root) throw Error("expected a directory of eight original search archives");
  const known={};
  for(let shard=0;shard<8;shard++){
    const folder=join(root,"search-input-"+shard);
    const manifest=JSON.parse(readFileSync(join(folder,"independent.json"),"utf8"));
    const required=eleven.representatives.filter((_,i)=>i%8===shard);
    if(manifest.cutoff!==157 || manifest.width!==476 || manifest.shards!==8 || manifest.shard!==shard ||
      manifest.missing.length || JSON.stringify(required)!==JSON.stringify(manifest.required) ||
      required.length!==Object.keys(manifest.certificates).length) throw Error("invalid search archive "+shard);
    for(const label of required) {
      if(Object.hasOwn(known,label)||!Object.hasOwn(manifest.certificates,label)) throw Error("missing or duplicate "+label);
      known[label]={...manifest.certificates[label],folder};
    }
  }
  const certificates={};
  for (const [label,record]of Object.entries(known)){
    const data=readFileSync(join(record.folder,label+".json"));
    if(createHash("sha256").update(data).digest("hex")!==record.sha256)throw new Error("changed numerical certificate "+label);
    const cert=JSON.parse(data),receipt=checkPiece(cert,157,476);
    if(receipt.fixed_residues.slice(1).join("-")!==label)throw new Error("incorrect numerical certificate name "+label);
    certificates[label]=cert;
  }
  const result=fullFinite(witness.primes,witness,seven,eleven,certificates,seven.representatives);
  const audit={
    WeightedCover:["leafOK_of_bucketOK","blockedFromPrimes_of_leaf","blockedFromPrimes_of_all_residues"].map(n=>"Fleet687.Weighted."+n),
    Transport:["Fleet687.Weighted.blocked_of_transport"], AddedWindow:["Fleet687.Weighted.blocked_of_added_window"], ...result.audit
  };
  const files={WeightedCover:read("../finite-next/WeightedCover.lean"),Transport:read("../finite-next/Transport.lean"),AddedWindow:read("AddedWindow.lean"),...result.files};
  if(result.complete){
    files.Bounds157=read("kernel/Bounds157.lean");
    audit.Bounds157=["coversFromPrimes_flip","no_cover_of_even_profile","integer_cover","cover_lower","not_cover_upper","cover_iff","exact_of_even"].map(n=>"Fleet687.Bounds157."+n);
    files.Exact157=[
      "import Bounds157","import Even157","","namespace Fleet687.Exact157","",
      "theorem exact_on_interval {x : ℕ} (lower : 157 ≤ x) (upper : x ≤ 162) : Erdos687.Y x = 475 :=",
      "  Fleet687.Bounds157.exact_of_even even_obstruction lower upper","",
      "#print axioms exact_on_interval","","end Fleet687.Exact157",""
    ].join("\n");
    audit.Exact157=["Fleet687.Exact157.exact_on_interval"];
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
