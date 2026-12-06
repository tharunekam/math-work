'use strict';
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const cp = require('node:child_process');
const root = __dirname;
const spec = JSON.parse(fs.readFileSync(path.join(root, 'manifest.json'),'utf8'));
const sha = b => crypto.createHash('sha256').update(b).digest('hex');
const archive = path.resolve(root,'../../uniform-7258/part-000');
if(sha(fs.readFileSync(archive)) !== '69a5ebd73d3cfac8535814856f42ccf1097295cfeeb36c075bd71084c7638ab1')throw Error('catalog archive');
const original = cp.execFileSync('tar',['-xJOf',archive,'./full.uniform.txt'],{maxBuffer:2_000_000});
if(sha(original) !== 'a55fb17325c2369bb961805617e3152ced23ab1eac50e0014a6ca37b493062e1')throw Error('catalog text');
const front = original.toString().trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number)).filter(p=>p[0]<9);
const oriented = new Map();
for(const p of front)for(const q of [p,p.map(k=>138-k).reverse()])oriented.set(q.join(','),new Set(q));
const shapes = [...oriented.values()];
if(front.length!==561||shapes.length!==1114)throw Error('front configurations');
const source = [null];
for(const [length,sign] of [[3,-1],[17,1]])
  for(let d=1;(length-1)*d<278;d++)
    for(let a=0;a+(length-1)*d<278;a++)
      source.push(Array.from({length},(_,j)=>sign*(1+a+j*d)));
if(source.length!==21461)throw Error('geometric source');
const raw = Buffer.concat(spec.parts.map(p=>{
  const part=fs.readFileSync(path.join(root,'physical-lrat',p.part));
  if(part.length!==p.bytes||sha(part)!==p.sha256)throw Error(p.part);
  return part;
}));
if(raw.length!==spec.packed_bytes||sha(raw)!==spec.packed_sha256)throw Error('byte stream');
let at=0,steps=0,hints=0,bytes=0;
function read(){
  let v=0,m=1;
  while(at<raw.length&&m<=2**35){
    const b=raw[at++];
    v+=(b%128)*m;
    if(b<128)return v;
    m*=128;
  }
  throw Error('invalid varint');
}
const covered=new Set();
for(const group of spec.groups){
  if(at!==group.offset)throw Error('source group offset');
  const n=read(),db=source.slice(),text=crypto.createHash('sha256');
  let groupHints=0,groupBytes=0;
  for(let k=0;k<n;k++){
    const c=Array.from({length:read()},()=>{const code=read();return (code%2?-1:1)*(1+(code>>1));});
    const hs=Array.from({length:read()},read),color=new Int8Array(279);
    if(!hs.length)throw Error('missing positive reason');
    for(const l of c){
      if(!l||Math.abs(l)>278||color[Math.abs(l)])throw Error('bad learned clause');
      color[Math.abs(l)]=-Math.sign(l);
    }
    for(let i=0;i<hs.length;i++){
      const row=db[hs[i]];
      if(!row)throw Error('future or absent reason');
      let unit=0;
      for(const l of row){
        const z=color[Math.abs(l)]*Math.sign(l);
        if(z>0)throw Error('satisfied hint');
        if(!z){if(unit)throw Error('multiple unknowns');unit=l;}
      }
      if(i+1===hs.length){if(unit)throw Error('missing final conflict');}
      else{if(!unit)throw Error('nonunit intermediate');color[Math.abs(unit)]=Math.sign(unit);}
    }
    const row=db.length+' '+c.join(' ')+' 0 '+hs.join(' ')+' 0\n';
    groupBytes+=Buffer.byteLength(row);text.update(row);groupHints+=hs.length;db.push(c);
  }
  if(n!==group.steps||groupHints!==group.hints||groupBytes!==group.bytes||
     text.digest('hex')!==group.sha256||at!==group.offset+group.packed_bytes)throw Error('group fingerprint');
  const target=group.clause.map(l=>Math.sign(l)*(2*Math.abs(l)-1));
  if(db.at(-1).join(',')!==target.join(','))throw Error('wrong physical conclusion');
  const matched=[];
  for(let j=0;j<shapes.length;j++)if(group.clause.every(l=>shapes[j].has(Math.abs(l)-1)===(l<0))){
    matched.push(j);covered.add(j);
  }
  if(matched.join(',')!==group.covers.join(','))throw Error('incorrect profile map');
  hints+=groupHints;steps+=n;bytes+=groupBytes;
}
if(at!==raw.length||covered.size!==1114||steps!==26838||hints!==529600||bytes!==11211120)throw Error('incomplete cover');
console.log(JSON.stringify({source:source.length-1,groups:spec.groups.length,front:front.length,oriented:covered.size,steps,hints,bytes,packedSHA256:sha(raw)}));
