"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const {extended,seed}=require("../replay-rank-five-2p50.cjs");
const src=fs.readFileSync(path.join(__dirname,"../wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0];
assert.equal(src.split("const rFloor=1n<<48n").length,2);
const model=Function(src.replace("const rFloor=1n<<48n","const rFloor=1n<<52n")+";return makeWideTail")()({rank:5,minRRoot:2**56});
function mulcert(row){const powers=[2n**3328n,13313n**64n,39937n**64n,1238926361552897n**8n,93461639715357977769163558199606896584051237541638188580280321n**2n,2n**104n];let a=4194304n,b=4196191n;for(const t of [...powers,...row.map(BigInt)]){a*=t+1n;b*=t}if(b<a)throw Error('nonpositive deficit');return (b-a)*10n**26n/b}
const meta=read("summary.json"),raw=[],counts={};
for(const filename of fs.readdirSync(__dirname).filter(x=>/^range-\d+\.json$/.test(x)).sort()){
 const chunk=read(filename);assert.equal(chunk.start,raw.length);raw.push(...chunk.records);assert.equal(chunk.end,raw.length);
}
for(const ix of meta.sources){
 const rows=extended.boundedExtension(seed.kept.slice(ix.seed,ix.seed+1),21,2**50-1).survivors.filter(z=>z.length===19);
 assert.equal(rows.length,ix.count);assert.equal(crypto.createHash("sha256").update(rows.map(z=>z.join(",")).join("\n")+"\n").digest("hex"),ix.sha256);
 for(let j=0;j<rows.length;j++){const [low,up,k]=raw[ix.start+j],r=rows[j];assert.equal(String(mulcert(r)),low);assert.equal(String(model.bound(r,2n**BigInt(k)-1n).upper),up);assert.ok(BigInt(up)<BigInt(low));counts[k]=(counts[k]||0)+1;}
}
assert.deepEqual(counts,meta.stats);console.log(raw.length,counts);
