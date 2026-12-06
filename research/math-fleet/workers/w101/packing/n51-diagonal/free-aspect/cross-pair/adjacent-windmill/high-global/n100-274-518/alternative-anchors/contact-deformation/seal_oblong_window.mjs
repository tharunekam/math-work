import fs from 'node:fs';
import zlib from 'node:zlib';
import crypto from 'node:crypto';
import {contactEquations} from './wide-contact.mjs';
import {recoverContactRectangle} from './exact_rectangles.mjs';
const [directory,start,stop,min,max]=process.argv.slice(2);const [first,end,lo,hi]=[start,stop,min,max].map(Number);const g='unknown-frame';
const reps=JSON.parse(fs.readFileSync('topology-representatives.json','utf8'));
const old=new Set(JSON.parse(zlib.gunzipSync(fs.readFileSync('old-rule-keys-through100.json.gz'))).map(([k,v])=>k+','+v));
const all=new Map(),existing=[],used=new Map(),inputs=[];let controls=0,capped=0;
for(let j=first;j<end;j+=50){
 const filename=directory+'/all-'+lo+'-'+hi+'-'+String(j).padStart(4,'0')+'-50.json.gz',dx=fs.readFileSync(filename),d=JSON.parse(zlib.gunzipSync(dx));
 inputs.push([filename.split('/').at(-1),crypto.createHash('sha256').update(dx).digest('hex'),d.cases.length,d.balanced.length,d.caps.length,d.old]);
 capped+=d.caps.length;
 for(const row of d.rows){
   const [k,mask,rep,W,H,signword]=row,tag=k+','+mask;
   if(old.has(tag))throw Error('claimed new but present in original book');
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
const rows=[...all.values()].sort((a,b)=>a[0]-b[0]||a[1].localeCompare(b[1]));
const report={range:[first,end],family:g,sourceFiles:inputs,bounds:[lo,hi],oldRules:130935,spectra:rows.length,
 cells:rows.reduce((sum,r)=>sum+r[0]*(r[0]+1),0),avoidFirstFour:rows.filter(r=>(BigInt('0x'+r[1])&15n)===0n).length,
 avoidFirstNine:rows.filter(r=>(BigInt('0x'+r[1])&511n)===0n).length,controlCount:controls,capped,
 columns:['parent','rawLeafMask:k-1','publishedContactRepresentative','width','height','orientationBits:j'],rows};
const output=directory+'/confirmed-'+g+'-'+String(first).padStart(4,'0')+'-'+String(end).padStart(4,'0')+'.json';
fs.writeFileSync(output,JSON.stringify(report)+'\n');console.log(JSON.stringify({...report,rows:rows.length,sourceFiles:inputs.length}));
