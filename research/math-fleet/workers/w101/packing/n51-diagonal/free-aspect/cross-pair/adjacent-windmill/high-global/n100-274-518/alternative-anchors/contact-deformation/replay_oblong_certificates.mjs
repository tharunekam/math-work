import fs from 'node:fs';
import zlib from 'node:zlib';
import crypto from 'node:crypto';
import path from 'node:path';
import {contactEquations} from './wide-contact.mjs';
import {recoverContactRectangle} from './exact_rectangles.mjs';
const [dir,...certificates]=process.argv.slice(2);
if(!dir||!certificates.length)throw Error('Supply packed contact archive directory followed by one or more JSON certificate files.');
const manifest=JSON.parse(fs.readFileSync(path.join(dir,'frame-certificates-0000-1550.json')));
const reps=Object.keys(manifest.archives).filter(k=>k.startsWith('contact-topologies-')).sort().flatMap(name=>{
 const bytes=zlib.gunzipSync(fs.readFileSync(path.join(dir,name)));
 if(crypto.createHash('sha256').update(bytes).digest('hex')!==manifest.archives[name].sha256)throw Error('changed source contact diagram');
 return JSON.parse(bytes);
});
const used=new Map(),all=new Map();
for(const filename of certificates){
 const d=JSON.parse(fs.readFileSync(filename));
 if(!Array.isArray(d.rows))throw Error('missing physical rows');
 for(const row of d.rows){
   const [k,mask,rep,W,H,signword]=row,tag=k+','+mask;
   if(all.has(tag))continue;
   const r=reps[rep],s=r[3],p=r[4].map(t=>t.slice(1)),n=p.length;
   if(!used.has(rep)){if(used.size>=32)used.delete(used.keys().next().value);used.set(rep,[contactEquations(p,s),contactEquations(p.map(([x,y,w,h])=>[y,x,h,w]),s)]);}
   const [x,y]=used.get(rep),bits=BigInt('0x'+signword),signs=p.map((_,i)=>(bits>>BigInt(i))&1n?1n:-1n);
   const evalRow=v=>v[n]*BigInt(H)+signs.reduce((a,t,j)=>a+t*v[j],0n);
   if(evalRow(x.boundary)!==x.det*BigInt(W))throw Error('outer width differs');
   const labels=x.short.map(v=>{const a=evalRow(v)-x.det,b=2n*x.det;if(a<=0||a%b)throw Error('fractional tile');return Number(a/b);});
   const physical=recoverContactRectangle(p,s,W,H,labels,x,y);
   if(!physical||physical.some((t,j)=>BigInt(t[3]-t[4])!==signs[j]))throw Error('failed physical replay');
   if(Math.min(W,H)!==k||Math.max(W,H)!==k+1||labels.some(a=>a>100)||new Set(labels).size!==labels.length)throw Error('invalid leaf inventory');
   if(labels.reduce((v,z)=>v|(1n<<BigInt(z-1)),0n).toString(16)!==mask)throw Error('leaf mask changed');
   const cells=new Uint8Array(W*H);
   for(const [z,b,c,w,h] of physical){
     if(b<0||c<0||b+w>W||c+h>H)throw Error('outside');
     for(let j=c;j<c+h;j++)for(let i=b;i<b+w;i++)if(cells[j*W+i]++)throw Error('overlap');
   }
   if(cells.some(t=>t!==1))throw Error('unfilled cell');
   all.set(tag,row);
 }
}
const rows=[...all.values()];
console.log(JSON.stringify({unique:rows.length,cellChecks:rows.reduce((sum,r)=>sum+r[0]*(r[0]+1),0),avoidFirstFour:rows.filter(r=>(BigInt('0x'+r[1])&15n)===0n).length,avoidFirstNine:rows.filter(r=>(BigInt('0x'+r[1])&511n)===0n).length}));
