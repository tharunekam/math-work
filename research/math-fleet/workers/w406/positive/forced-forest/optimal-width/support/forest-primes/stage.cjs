"use strict";
const path = require("node:path");
const fs = require("node:fs");
const crypto = require("node:crypto");
const {verify} = require("./certify.cjs");
const {render} = require("./render_indexed.cjs");
const sha = bytes => crypto.createHash("sha256").update(bytes).digest("hex");

function plan(corpus, modules, indexedSource, expected, limit) {
  const selected = limit === corpus.rows.length ? corpus
    : {rows:corpus.rows.slice(0,limit),targets:corpus.targets.filter(n=>BigInt(n)<=corpus.rows[limit-1].n)};
  if(!selected.targets.length)throw Error("Choose a larger prefix containing at least one required prime");
  const table = render(selected);
  const prefix = "MathFleet.W406.ForestPrimes.";
  const ns = "MathFleet.W406.IndexedPrimeTable";
  const entries=[];
  const output=new Map();
  const add=(name,source,deps,theorem)=>{
    const file=name.replaceAll(".","/")+".lean";
    if(output.has(file))throw Error("Repeated module "+name);
    const row={module:name,path:file,bytes:Buffer.byteLength(source),sha256:sha(source),imports:deps,theorem};
    entries.push(row);output.set(file,source);
    return row;
  };
  const original = new Map([
    ["MathFleet.W406.LucasArithmetic.Core","c8ee6d16a0fd0f4b7233de6a2c323c2b1f1cf6d3ca237f0b082d499e2f6c0376"],
    ["MathFleet.W406.LucasArithmetic.PrimalityAPI","64ad4ba1ee8f1fcd2d4b9cd941ae0fc4dd313f6a2ab9f02090a3a5492e7e1d5b"]
  ]);
  if(modules.length!==2 || sha(indexedSource)!=="033528e8cf98357a941fc50fb89fac4053c6a33d2471b49511bea89fc76760f9")throw Error("Unknown primality interface");
  for(const m of modules) {
    const row=add(m.spec.module,m.content,m.spec.imports,m.spec.theorem);
    if(row.sha256!==m.spec.sha256 || row.sha256!==original.get(row.module))throw Error("Original Lucas module differs: "+row.module);
  }
  add(prefix+"IndexedPrimeTable",indexedSource,["MathFleet.W406.LucasArithmetic.PrimalityAPI"],ns+".prime_at");
  for(const [shortName,source] of table) {
    const deps=[...source.matchAll(/^public import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
    const known=new Set(entries.map(entry=>entry.module));
    if(deps.some(d=>!known.has(d)))throw Error("Missing dependency: "+shortName);
    const e=add(prefix+shortName,source,deps,shortName==="All"?ns+".ForestCorpus.required_prime":null);
    if(limit===corpus.rows.length) {
      const pinned=expected.find(item=>item.name===shortName);
      if(!pinned||pinned.sha256!==e.sha256||pinned.size!==e.bytes)throw Error("Original rendered source differs: "+shortName);
    }
  }
  return {entries,output,rows:selected.rows.length,targetCount:selected.targets.length};
}

module.exports={plan};

if(require.main===module){
  const [output,count]=process.argv.slice(2);
  if(!output)throw Error("Use stage.cjs <new-output-directory> [prefix ending row count]");
  const b64=fs.readFileSync(path.join(__dirname,"complete.b64"),"ascii");
  const bytes=Buffer.from(b64,"base64");
  if(sha(bytes)!=="c9fc755f42c0ba7cc644c2c4c480f2e2e51c0e2f1cf5f3eb5c6216ac121abac8")throw Error("Archive digest mismatch");
  const corpus=verify(bytes),limit=count===undefined?corpus.rows.length:Number(count);
  if(!Number.isInteger(limit)||limit<=0||limit>corpus.rows.length)throw Error("Invalid row limit");
  const lucas=path.resolve(__dirname,"../lucas-arithmetic");
  const read=(d,p)=>fs.readFileSync(path.join(d,p),"utf8");
  const mods=["manifest.json","primality-api.json"].map(file=>{
    const spec=JSON.parse(read(lucas,file)).modules[0];
    return {spec,content:read(lucas,spec.path)};
  });
  const bridge=read(__dirname,"IndexedPrimeTable.lean");
  const manifests=JSON.parse(read(__dirname,"rendered.json"));
  const q=plan(corpus,mods,bridge,manifests.moduleSha256,limit);
  const out=path.resolve(output);
  fs.mkdirSync(out);
  for(const [relative,source] of q.output) {
    const target=path.join(out,relative);
    fs.mkdirSync(path.dirname(target),{recursive:true});
    fs.writeFileSync(target,source,{flag:"wx"});
  }
  const manifest={formal_conjectures:"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    mathlib:"0df444a360eaa60ab8c11dca51a86af692955474",lean:"819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    packed_sha256:sha(bytes),rows:q.rows,required_primes:q.targetCount,modules:q.entries};
  fs.writeFileSync(path.join(out,"manifest.json"),JSON.stringify(manifest,null,2)+"\n",{flag:"wx"});
  fs.copyFileSync(path.join(lucas,"check_scalar_modules.py"),path.join(out,"check_scalar_modules.py"),fs.constants.COPYFILE_EXCL);
  console.log(JSON.stringify({rows:q.rows,required:q.targetCount,modules:q.entries.length,manifest:sha(JSON.stringify(manifest,null,2)+"\n")}));
}
