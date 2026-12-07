"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process");
const dir=process.argv[2]?path.resolve(process.argv[2]):path.join(__dirname,"first-55-data"),ar=path.resolve(__dirname,"../../../arithmetic/column-block-capacity");
const n=55,K=256n*55n**2n,groups=[["586062",[58,60,62]],["646668",[64,66,68]],["70",[70]],["74",[74]],["76",[76]]],P=JSON.parse(fs.readFileSync(path.join(dir,"natural-55-57.json"))).find(v=>v.n===n).permanent;
function data(name){return JSON.parse(fs.readFileSync(path.join(dir,name)));}
function rows(energies){const a=[];for(const L of energies){let v=data("55-"+L+".json").rr;assert(v.n===n&&v.L===L&&!v.limited&&v.leaves===v.rows.length);for(const sparse of v.rows){const f=Array.from({length:n},(_,j)=>j);for(const [i,j]of sparse)f[i]=j;assert(f[0]===0&&new Set(f).size===n&&f.every(j=>j>=0&&j<n)&&f.reduce((z,j,i)=>z+(j-i)**2,0)===L);a.push({L,f,sparse});}}return a;}
if(process.argv[3]==="chunk"){
 const tag=process.argv[4],start=+process.argv[5],stop=+process.argv[6],entry=groups.find(v=>v[0]===tag),r=rows(entry[1]),cert=data("55-"+tag+"-planes.json"),{makeTangent}=require(path.join(ar,"tangent")),{groups:g}=require(path.join(ar,"transposition-panels"));
 const result=[];for(let i=start;i<stop;i++){const p=cert.proofs[i],ref=r[p.id],t=makeTangent(ref.f,g(n),P);assert(t&&ref.L===p.L);assert.deepEqual(ref.sparse,p.anchor);let min=null;
 for(const j of p.covered){const a=r[j],z=t.lower(a.f)*K-BigInt(a.L)*t.scale;assert(z>0n);if(min===null||z<min)min=z;}
 assert(min!==null&&p.covered.includes(p.id));const v=String(min*1000000000n/(K*t.scale));assert(v===p.minimumSlackBillionths);result.push(v);}
 console.log(JSON.stringify(result));return;
}
const output=[];for(const [tag,energies]of groups){
 const r=rows(energies),cert=data("55-"+tag+"-planes.json");assert(cert.rows===r.length&&cert.active===0);const seen=new Set();
 for(const p of cert.proofs)for(const j of p.covered){assert(j>=0&&j<r.length&&!seen.has(j));seen.add(j);}assert(seen.size===r.length);
 const values=[];for(let i=0;i<cert.proofs.length;i+=3){values.push(...JSON.parse(cp.execFileSync(process.execPath,["--max-old-space-size=180","--max-semi-space-size=1",__filename,dir,"chunk",tag,i,Math.min(i+3,cert.proofs.length)],{encoding:"utf8"})));}
 output.push({energy:energies,rows:r.length,canonicalTangents:cert.proofs.length,minimumSlackBillionths:Math.min(...values.map(Number))});
}
assert(output.reduce((a,b)=>a+b.rows,0)===12007);console.log(JSON.stringify(output,null,2));
