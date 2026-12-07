import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const [rowsPath,permissionPath,nativePath,rootPath,inputPath,closurePath,firstPath,secondPath]=process.argv.slice(2);
assert(secondPath);
const file=p=>readFileSync(p), json=p=>JSON.parse(file(p)),sha=v=>createHash('sha256').update(v).digest('hex');
const readCube=(o,field='bitmask')=>{const a=inflateSync(Buffer.from(o[field+'_zlib_base64'],'base64'));assert.equal(sha(a), o[field+'_sha256']);return a;};
const active=readCube(json(nativePath),'native'), allow=new Set(file(permissionPath).toString().trim().split('\n').map(l=>l.trim().split(/\s+/).map(Number)).map(([m,j])=>8192*m+j));
const model=file(rowsPath);assert.equal(sha(model),'1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5');
const resid=new Set(json(rootPath).alternatives.map(r=>r.id));
const first=json(firstPath),second=json(secondPath),base=file(inputPath),physical=readCube(json(closurePath));
const poly=(x,y,sub)=>{let v=0;for(let i=0,p=1;i<7;i++,p*=3){v+=p*((x%3+(sub?2:1)*(y%3))%3);x=Math.floor(x/3);y=Math.floor(y/3);}return v;};
const neg=x=>poly(0,x,true), rep=x=>Math.min(x,neg(x)),bit=(a,k)=>(a[k>>>3]>>>(k%8))&1;
function roots(d,t){const ds=[...new Set([rep(d),rep(poly(d,t,true)),rep(poly(d,t,false))])].sort((a,b)=>a-b);return ds.map(d=>d*2187+t);}
function intersection(S,V){return new Set([...S].filter(v=>V.has(v)));}
const before=Array(36).fill(0),after=Array(36).fill(0),bank=Array.from({length:36},()=>new Map),catalog=Array(36).fill(null),bits=Buffer.alloc(36*1024),dropped=[];
for(let ptr=0;ptr<model.length;ptr+=55){
 let m=model[ptr],j=model.readUInt16LE(ptr+1),id=m*8192+j,a=[];
 for(let n=0;n<13;n++)a.push([model.readUInt16LE(ptr+3+n*4), model.readUInt16LE(ptr+5+n*4)]);
 const dirs=new Set(a.map(q=>q[0]));
 catalog[m]=catalog[m]===null?dirs:intersection(catalog[m],dirs);
 if(!bit(active,id)||!allow.has(id)||(m===19&&!resid.has(j)))continue;
 if(a.some(([d,t])=>bit(base,2187*d+t)))continue;
 before[m]++;const keys=[...new Set(a.map(([d,t])=>roots(d,t)[0]))].sort((a,b)=>a-b);
 let fails=keys.filter(k=>bit(physical,k));if(fails.length){dropped.push([m,j,fails]);continue;}
 after[m]++;bits[id>>>3]|=1<<(id%8);
 for(const k of keys){if(!bank[m].has(k))bank[m].set(k,[]);bank[m].get(k).push(id);}
}
assert.deepEqual(before,first.prior_counts);assert.deepEqual(after,first.signed_counts);assert.deepEqual(dropped,first.removed);assert.equal(sha(bits),first.native_sha256);
for(let m=0;m<36;m++){assert.equal(catalog[m].size,4);assert.deepEqual([...catalog[m]].sort((a,b)=>a-b),second.native_marks[m].support);}
const firstKeys=first.additional_complete_long_families.map(r=>[r.key,r.mark]),secondKeys=second.signed_exclusions.map(([k,marks])=>[k,+Object.keys(marks)[0]]);
const certs=[...firstKeys,...secondKeys];const out=Buffer.from(physical);let incidentChecks=0;
for(const[k,m]of certs){
 const t=k%2187,d=Math.floor(k/2187),ks=roots(d,t);
 assert.equal(ks[0],k);assert.equal(ks.length,3);assert(t);
 const line=new Set(ks.map(k=>Math.floor(k/2187)).concat(rep(t)));
 assert.equal(line.size,4);assert(intersection(line,catalog[m]).size>0);assert(!bank[m].has(k));incidentChecks+=after[m];
 for(const u of ks){assert(!bit(out,u));out[u>>>3]|=1<<(u%8);}
}
assert.equal(sha(out),second.bitmask_sha256);
console.log(JSON.stringify({before:before.reduce((a,b)=>a+b),after:after.reduce((a,b)=>a+b),removed:dropped.length,projective_lines_with_positive_nonshort_meet:certs.length,compatible_host_checks:incidentChecks,bitmask_sha256:sha(out),native_sha256:sha(bits)}));
