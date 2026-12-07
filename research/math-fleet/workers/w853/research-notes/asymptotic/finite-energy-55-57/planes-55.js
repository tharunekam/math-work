"use strict";
const cp=require("node:child_process"),fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const t=require("../../arithmetic/column-block-capacity/tangent"),{groups}=require("../../arithmetic/column-block-capacity/transposition-panels");
const original=require("../../arithmetic/natural-normalized-21-169.json").rows.find(x=>x.order===55).permanent;
const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),n=55,K=256n*BigInt(n*n),rows=[];
for(const h of packet){const r=JSON.parse(fs.readFileSync(h,"utf8"));assert(r.n===n&&!r.limited&&r.leaves===r.rows.length);
 for(const w of r.rows){const f=Array.from({length:n},(_,i)=>i);for(const [i,j] of w)f[i]=j;assert(f[0]===0&&new Set(f).size===n&&f.every(j=>j>=0&&j<n)&&f.reduce((s,j,i)=>s+(j-i)**2,0)===r.L);rows.push({f,L:r.L});}}
if(process.argv[3]==="one"){const req=JSON.parse(fs.readFileSync(0,"utf8")),id=req.id,p=t.makeTangent(rows[id].f,groups(n),original);assert(p);
 const covered=[];let lowest=null;for(const i of req.active){const gap=K*p.lower(rows[i].f)-BigInt(rows[i].L)*p.scale;if(gap>0n){covered.push(i);if(lowest===null||gap<lowest)lowest=gap;}}
 assert(covered.includes(id));console.log(JSON.stringify({id,covered,slackBillionths:String(lowest*1000000000n/(K*p.scale))}));return;}
function choose(active){const cl=new Map();for(const i of active){const k=rows[i].f.slice(1,4).join(",");if(!cl.has(k))cl.set(k,[]);cl.get(k).push(i);}
 let group=[];for(const a of cl.values())if(a.length>group.length)group=a;const counts=Array.from({length:n},()=>new Uint32Array(n));
 for(const i of group)for(let j=1;j<n;j++)counts[j][rows[i].f[j]]++;let id=group[0],v=-1;for(const i of group){let c=0;for(let d=1;d<n;d++)c+=counts[d][rows[i].f[d]];if(c>v){id=i;v=c;}}return id;}
let active=rows.map((r,i)=>i);const proofs=[];while(active.length){const id=choose(active),a=JSON.parse(cp.execFileSync(process.execPath,["--max-old-space-size=140","--max-semi-space-size=1",__filename,process.argv[2],"one"],{input:JSON.stringify({id,active}),encoding:"utf8",maxBuffer:16000000}));
 assert(a.id===id&&a.covered.includes(id));const done=new Set(a.covered);active=active.filter(i=>!done.has(i));proofs.push(a);}
console.log(JSON.stringify({order:n,number:rows.length,proofs,remaining:active.length}));
