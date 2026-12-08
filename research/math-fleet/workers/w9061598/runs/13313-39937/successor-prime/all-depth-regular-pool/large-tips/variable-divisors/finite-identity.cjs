"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {cofactorHits}=require("./replay.cjs");
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
const names=[...new Set(["223","607",...read("../pool-63.json").labels])].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
const rows=[];
for(const [tag,base] of [["F","1238926361552897"],["P","93461639715357977769163558199606896584051237541638188580280321"]]){
  const hits=[],fits=fs.readdirSync(__dirname).filter(x=>x.startsWith(tag+"-hits-")).sort();let end=0;
  for(const f of fits){const h=read(f);assert.equal(h.first,end);assert.ok(h.end>h.first&&h.end<=names.length);assert.equal(h.throughExclusive,4088);
    assert.deepEqual(cofactorHits(base,names.slice(h.first,h.end),4088),h.hits);hits.push(...h.hits);end=h.end;}
  assert.equal(end,names.length);const orbits=Array.from({length:4088},()=>[]);for(const row of hits)for(const v of row.indices)orbits[v].push(BigInt(row.q));
  const mask=(1n<<4096n)-1n;let k=(BigInt(base)+3n)/4n&mask;let checked=0,nontrivial=[];
  function valuation(x){assert.notEqual(x,0n);let a=0;while((x&1n)===0n){a++;x>>=1n}return a;}
  for(let v=0;v<4088;v++){const ds=[1n];for(const q of orbits[v]){const n=ds.length;for(let i=0;i<n;i++)ds.push(ds[i]*q);}
    for(const d of ds){assert.ok(d<1n<<4000n);const value=valuation((k+d)&mask),other=valuation(d+1n);assert.equal(value,other);checked++;if(d>1n)nontrivial.push({v,d:String(d),value});}
    if(v===4087)assert.equal(k,1n);k=(4n*k*k-6n*k+3n)&mask;}
  rows.push({tag,base,checked,nontrivial,labels:names.length,covered:[0,4088],fixed:4087});
}
assert.deepEqual(rows,read("finite-identity.json"));console.log(JSON.stringify(rows));
