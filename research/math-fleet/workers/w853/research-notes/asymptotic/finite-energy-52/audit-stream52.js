"use strict";
const fs=require("node:fs"),zlib=require("node:zlib"),crypto=require("node:crypto"),path=require("node:path"),assert=require("node:assert/strict");
const base=__dirname,src=path.join(base,"research-notes/asymptotic"),saved=path.join(base,"saved");
async function audit(L,stem) {
 const file=name=>path.join(saved,name),name=stem+"-"+L;
 const stats=fs.readFileSync(file("enum-"+name+".log"),"utf8").trim().split(/\s+/);
 assert.equal(stats[0],"summary");assert.equal(Number(stats[3]),0);
 const [visits,leaves,,directions,cells]=stats.slice(1).map(Number);
 const expected=crypto.createHash("sha256");
 const raw=fs.createReadStream(file("enum-"+name+".out.gz")).pipe(zlib.createGunzip());
 for await (const chunk of raw) expected.update(chunk);
 const {n,features,tests,directions:axes}=JSON.parse(zlib.gunzipSync(fs.readFileSync(file("features-"+name+".json.gz"))));
 const edge=stem==="edge"; assert.equal(n,52);
 const run=require(path.join(src,edge?"standard-edge-enum52":"standard-enumeration")).enumerate;
 const gram=require(path.join(base,"gram-full.json")),visit=require(path.join(src,"exact-energy-path")).visit;
 const context=require(path.join(src,edge?"edge-gram52":"past-gram")).context;
 const observed=crypto.createHash("sha256");let buf="";
 const out=run(n,L,features,tests,axes,gram,visit,context,(f,mask)=>{
  for(let j=1;j<n;j++)if(f[j]!==j)buf+=j+":"+f[j]+",";
  buf+=" "+mask+"\n";if(buf.length>=65536){observed.update(buf);buf="";}
 });
 observed.update(buf);const actual=observed.digest("hex"),wanted=expected.digest("hex");
 assert.deepEqual(out,{n,L,cells,directions,visits,leaves});assert.equal(actual,wanted);
 const result={...out,streamSha256:actual};fs.writeFileSync(file("audit-"+name+".json"),JSON.stringify(result)+"\n");console.log(JSON.stringify(result));
}
if(require.main===module)audit(+process.argv[2],process.argv[3]).catch(e=>{console.error(e);process.exitCode=1;});
module.exports={audit};
