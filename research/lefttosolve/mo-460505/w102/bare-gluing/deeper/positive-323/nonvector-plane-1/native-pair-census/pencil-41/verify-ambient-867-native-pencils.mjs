import assert from 'node:assert/strict';
import {readFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {study,folder,read} from './inputs.mjs';

const digest=b=>createHash('sha256').update(b).digest('hex');
const add=(x,y)=>x||y?(x+y)%3+3*add(Math.floor(x/3),Math.floor(y/3)):0;
const neg=x=>add(x,x),rep=x=>Math.min(x,neg(x));
const precomputed=process.env.W102_867_CATALOG;
const temp=precomputed||mkdtempSync(join(tmpdir(),'w102-867-'));
try{
 const command=fileURLToPath(new URL('./verify-ambient-867.mjs',import.meta.url));
 if(!precomputed)execFileSync(process.execPath,['--max-old-space-size=80',command],{env:{...process.env,W102_EXPORT_867:temp},stdio:'inherit'});
 assert.equal(digest(readFileSync(join(temp,'initial.txt'),'utf8').trimEnd()+'\n'),'e2f4099d1c0e78b57c0fb8aeae4b2c2ad3068dbc85fb0fbb9ac17805b22ca61a');
 assert.equal(digest(readFileSync(join(temp,'cases.txt'),'utf8').trimEnd()+'\n'),'4f5c54746ed888344be918160f6faa522424a84ca84afab1bb1ba3339f69c59e');
 const lines=(f)=>readFileSync(join(temp,f),'utf8').trim().split('\n').map(l=>l.split(' ').map(Number));
 const baseline=new Map(lines('initial.txt'));
 const rows=lines('cases.txt').map(r=>({id:r[0],space:r[1],template:r[2],pairs:Array.from({length:13},(_,j)=>r.slice(3+2*j,5+2*j))}));
 const old=read(folder+'/ambient-867-line-pencils.json'),doc=read(folder+'/ambient-867-native-pencils.json');
 const raw=inflateSync(Buffer.from(read(study+'/short-domain/nonvector-fragments.json').data,'base64'));
 assert.equal(digest(raw),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
 const fragments=JSON.parse(raw),remaining=new Set(old.remaining_design_ids),tally={};
 for(const [id,line,anchor,finalSize,steps] of doc.certificates){
  assert(remaining.delete(id));const table=new Map([...baseline,...rows[id].pairs]),H=new Set([0]);
  for(const [d]of rows[id].pairs){H.add(d);H.add(neg(d));}
  assert.equal(H.size,27);const L=new Set(line);assert.equal(L.size,3);
  const sub=(x,y)=>add(x,neg(y)),third=(x,y)=>{assert(x!==y);const d=rep(sub(x,y));assert(table.has(d));return sub(table.get(d),add(x,y));};
  assert.equal(third(line[0],line[1]),line[2]);assert(line.some(x=>x===0));
  for(let i=0;i<3;i++)assert(baseline.has(rep(sub(line[i],line[(i+1)%3]))));
  const parent=Array.from({length:2187},(_,i)=>i);
  function root(x){assert(Number.isInteger(x)&&x>=0&&x<2187);while(parent[x]!==x){parent[x]=parent[parent[x]];x=parent[x];}return x;}
  function unite(x,y){assert(!L.has(x)&&!L.has(y));const a=root(x),b=root(y);assert(a!==b);parent[a]=b;}
  for(const sid of steps){const [kind,...a]=doc.catalogue[sid];tally[kind]=(tally[kind]||0)+1;
   if(kind==='vector'){const [x,y]=a;assert(line.every(z=>H.has(z))&&H.has(x)&&H.has(y));unite(x,y);}
   else if(kind==='axis'){const [l,x,y]=a;assert(L.has(l));assert.equal(third(l,x),y);unite(x,y);}
   else if(kind==='fragment'){const [fid,h,l,m,x,y]=a;assert(l!==m&&L.has(l)&&L.has(m));const F=new Set(fragments[fid][1].map(u=>add(u,h)));assert([l,m,x,y].every(z=>F.has(z)));unite(x,y);}
   else if(kind==='class'){const [x,y,z]=a;assert.equal(root(x),root(y));assert.equal(third(x,y),z);unite(x,z);}
   else if(kind==='move'){const [member,x,y,h,u,v]=a;assert(!L.has(member)&&x!==y);const cand=[x,y,u,v];assert(cand.every(z=>L.has(z)||root(z)===root(member)));
    assert(L.has(add(x,h))&&L.has(add(y,h)));unite(add(u,h),add(v,h));}
   else throw Error('unrecognized operation '+kind);
  }
  const component=parent.map((_,i)=>i).filter(i=>!L.has(i)&&root(i)===root(anchor));
  assert.equal(component.length,finalSize);assert(finalSize>=25);
 }
 assert.deepEqual([...remaining],doc.remaining_design_ids);
 console.log(JSON.stringify({pencil_rejections:doc.certificates.length,replayed_operations:tally,remaining:remaining.size}));
}finally{if(!precomputed)rmSync(temp,{recursive:true,force:true});}
