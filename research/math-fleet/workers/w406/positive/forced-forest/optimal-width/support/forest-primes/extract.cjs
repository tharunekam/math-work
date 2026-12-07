"use strict";
// Instrument the original W114 degree reader with its original price callback.
// All lower rows pass the original W406 necessity verifier unchanged.
function extract({reader, choose, verifier, prime, outer, supplement, seed}) {
  const edges=new Set(), prices=new Set(), mersenne=new Set(), reference=new Set();
  const extras=new Map(supplement.certificates.map(row=>[row.pre,row.cert]));
  function consume(row) {
    verifier.consume(row);
    if(!row)return;
    for(const charge of row[2])prices.add(String(Array.isArray(charge)?charge[0]:charge));
    for(const p of row[3])edges.add(String(p));
    if(row[1]!==null)mersenne.add(String((1n<<BigInt(row[1]))-1n));
  }
  consume(outer.root43certificate);
  outer.root43certificate[3].forEach(p=>reference.add(String(p)));
  const stack=[[seed,null,true]];
  let rows,visited=0,used=0;
  reader.observe=r=>{rows=r;};
  while(stack.length) {
    const [state,parent,active]=stack.pop(), pre=visited++, orig=reader.step(state,parent);
    orig.children.forEach(n=>reference.add(String(n.b)));
    let degree=0;
    if(active) {
      let cert=null;
      if(!orig.terminal) {
        for(let i=orig.children.length-1;i>=0;i--) {
          const p=BigInt(orig.children[i].b);
          if(!prime(p))continue;
          const extra=extras.get(pre);
          if(extra?.q===String(p)){cert=extra;used++;}
          else cert=choose(state,p,rows);
          if(cert){degree=i+1;break;}
        }
      }
      consume(cert?[cert.q,cert.mersenne,cert.charges.map(c=>[c.q,c.shares??1]),
        orig.children.slice(0,degree).map(n=>String(n.b)),cert.weight_den??1]:null);
    }
    for(let i=orig.children.length-1;i>=0;i--)stack.push([orig.children[i],orig.z,active&&i<degree]);
  }
  for(const row of outer.afterPrime47){consume(row);if(row)row[3].forEach(p=>reference.add(String(p)));}
  const lower=new Set([...edges,...prices,...mersenne]);
  const targets=[...new Set([...lower,...reference])].sort((a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0);
  const census=verifier.finish();
  if(visited!==369516||used!==139||census.states!==355464||census.edges!==355463||
     census.distinct_products!==355464||census.primality_values!==9657||lower.size!==9657||
     reference.size!==7149||targets.length!==9770||String(reader.position())!=="727682,46351,278368,-1")
    throw Error("Wrong complete lower/upper traversal");
  return {targets,roles:{edges:edges.size,prices:prices.size,mersenne:mersenne.size},census};
}
module.exports={extract};

if(require.main===module) {
  const fs=require("node:fs"),path=require("node:path"),Module=require("node:module"),crypto=require("node:crypto");
  const [root,output]=process.argv.slice(2);
  if(!root||!output)throw Error("Usage: node extract.cjs <math-work> <new-output.json>");
  const workers=path.resolve(root,"research/math-fleet/workers");
  const forest=path.join(workers,"w406/positive/forced-forest");
  const num=path.join(workers,"w114/runs/20261205-erdos1052-43-certificate/numerical");
  const opt=path.join(forest,"optimal-width");
  const json=f=>JSON.parse(fs.readFileSync(f,"utf8"));
  const name=path.join(num,"47-degree-replay.cjs");
  const source=fs.readFileSync(name,"utf8"), mark="    const children=eligible.filter(t=>t.q<z).map(t=>({";
  const hash=crypto.createHash("sha1").update("blob "+Buffer.byteLength(source)+"\0").update(source).digest("hex");
  if(hash!=="901a5273ac2c776c8e0540cbc5f5921e53c18df6"||source.split(mark).length!==2)throw Error("Unknown decoder");
  const patched=new Module(name,module);
  patched.filename=name;patched.paths=Module._nodeModulePaths(num);
  patched._compile(source.replace(mark,"    if(this.observe)this.observe(rows);\n"+mark),name);
  const reader=new patched.exports.DegreeReader(fs.readFileSync(path.join(num,"47-degree-v2.lean"),"utf8"),json(path.join(num,"47-degree-v2-cursors.json")));
  const outer=json(path.join(opt,"outer-certificate.json")), supp=json(path.join(opt,"supplement.json"));
  const original=json(path.join(forest,"lucas-90.json"));
  const math=require(path.join(num,"high_horizon.cjs"));
  const {verifyPrimeArchive}=require(path.join(forest,"verify-primes.cjs"));
  const {verifyForcedTree}=require(path.join(forest,"verify.cjs"));
  const {packResources}=require(path.join(forest,"packing.cjs"));
  const {makeCutoffChecker}=require(path.join(forest,"lower.cjs"));
  const prime=verifyPrimeArchive(original).prime, fullPrime=verifyPrimeArchive(original.concat(outer.newLucas)).prime;
  const cap=(1n<<90n)-1n, choose=makeCutoffChecker(math,prime,cap,packResources);
  const rootState={...outer.seed,b:BigInt(outer.seed.b),D:BigInt(outer.seed.D),X:outer.seed.X.map(BigInt)};
  const verifier=verifyForcedTree(cap,fullPrime,rootState);
  const result=extract({reader,choose,verifier,prime,outer,supplement:supp,seed:json(path.join(opt,"verified.json")).substate});
  const data=JSON.stringify(result.targets)+"\n";
  if(crypto.createHash("sha256").update(data).digest("hex")!=="f21d16e50a40978a7e62c4f992b87e7d2345ad81a1b05a47a452cbbbc066623f")throw Error("Different prime inventory");
  fs.writeFileSync(output,data,{flag:"wx"});
  console.log(JSON.stringify({roles:result.roles,census:result.census}));
}
