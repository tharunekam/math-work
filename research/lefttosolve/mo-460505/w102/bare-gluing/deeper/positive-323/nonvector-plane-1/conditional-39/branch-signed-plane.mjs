import assert from 'node:assert/strict';
import fs from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';

const [sourceFile,implicationsFile,outputDir,beginArg,endArg,...maskFiles]=process.argv.slice(2);
const read=p=>JSON.parse(fs.readFileSync(p)),sha=b=>createHash('sha256').update(b).digest('hex');
const input=read(sourceFile),imp=read(implicationsFile),N=2187,add=new Int16Array(N*N),neg=new Int16Array(N),rep=new Int16Array(N),dif=new Int16Array(N*N);
for(let t=1;t<N;t++)for(let u=0;u<=t;u++){
 const q=3*add[Math.floor(t/3)*N+Math.floor(u/3)]+(t+u)%3;add[t*N+u]=add[u*N+t]=q;
}
for(let x=0;x<N;x++){neg[x]=add[x*N+x];rep[x]=Math.min(x,neg[x]);}
for(let x=0;x<N;x++)for(let y=0;y<N;y++)dif[x*N+y]=add[x*N+neg[y]];
const sum=(x,y)=>add[x*N+y],minus=(x,y)=>dif[x*N+y],initial=new Int16Array(N).fill(-1),ns=new Uint8Array(N);
const spec=input.catalogue,enc=digits=>digits.reduce((a,b)=>a*3+b,0);initial[1]=0;
for(const [i,j,k]of spec.specification){
 const pt=[[i,0],[j,0],[k,1]].map(([q,w])=>enc([...spec.rows[q],(spec.phases[q]+w)%3]));
 const s=sum(pt[0],sum(pt[1],pt[2]));
 for(let p=0;p<3;p++)for(let q=0;q<p;q++){
   const d=rep[minus(pt[p],pt[q])];assert(initial[d]===-1||initial[d]===s);initial[d]=s;
 }
}
for(const d of input.certified_nonshort)ns[d]=1;
for(let d=1;d<N;d++)if(initial[d]>0){ns[d]=1;ns[rep[initial[d]]]=1;}
const masks=maskFiles.map(f=>{const obj=read(f),b=inflateSync(Buffer.from(obj.bitmask_zlib_base64,'base64'));assert.equal(sha(b),obj.bitmask_sha256);return b});
assert.equal(masks.length,6);
const allowed=Uint8Array.from({length:N},()=>0),U=[...input.required_points,...input.eligible_points].sort((a,b)=>a-b);
assert.equal(U.length,new Set(U).size);assert.equal(input.required_points.length,17);U.forEach(x=>allowed[x]=1);
const banned=new Uint8Array(N*N);
for(const d of new Set([...Array(N).keys()].map(i=>rep[i]))){if(!d)continue;for(let s=0;s<N;s++){const v=d*N+s;if(masks.some(m=>m[v>>3]&(1<<(v%8))))banned[v]=1;}}
for(const [d,t]of input.supplemental_cells)banned[d*N+t]=1;
function lineFacts(values,x,y,z){
 if(x===y||x===z||y===z)return null;
 const t=sum(x,sum(y,z)),dirs=[...new Set([rep[minus(x,y)],rep[minus(x,z)],rep[minus(y,z)]])];
 if(t!==0&&values[rep[t]]===0)return null;
 for(const d of dirs)if(banned[d*N+t]||(t===0&&ns[d])||(values[d]>=0&&values[d]!==t))return null;
 return {dirs,t};
}
function branch(points,det,trail,stats){
 stats.visited++;const P=new Set(points);let periodic=0,group;
 while(true){
   let assigned=false;const old=P.size;
   for(const x of P)for(const y of imp[x]||[])P.add(y);
   if(P.size>27||[...P].some(x=>!allowed[x]))return false;
   const W=[...P].sort((a,b)=>a-b);group=new Map();
   for(let i=1;i<W.length;i++)for(let j=0;j<i;j++){
     const a=W[i],b=W[j],r=dif[a*N+b],d=rep[r];
     if(!group.has(d))group.set(d,[]);
     group.get(d).push([a,b,r===d?a:b]);
     if(det[d]>=0){
       const z=minus(det[d],sum(a,b));if(!allowed[z])return false;
       const fact=lineFacts(det,a,b,z);if(!fact)return false;
       for(const s of fact.dirs)if(det[s]<0){det[s]=fact.t;assigned=true;}
       P.add(z);if(P.size>27)return false;
     }
   }
   if(P.size!==old)continue;
   for(const [d,G]of group){
     if(G.length<3)continue;
     const x=G[0][2],y=G[1][2],z=G[2][2],line=lineFacts(det,x,y,z);
     const T=new Set(P);for(const q of P){T.add(sum(q,d));T.add(minus(q,d));}
     const canTranslate=(!periodic||periodic===d)&&!ns[d]&&det[d]<=0&&!banned[d*N]&&T.size<=27&&[...T].every(q=>allowed[q]);
     if(G.length>=4||!line){
       if(!canTranslate)return false;
       periodic=d;
       if(det[d]<0){det[d]=0;assigned=true;}
       for(const q of T)P.add(q);
     }else if(!canTranslate){
       for(const u of line.dirs)if(det[u]<0){det[u]=line.t;assigned=true;}
     }
   }
   if(!assigned&&P.size===old)break;
 }
 const missing=[...group].filter(([d])=>det[d]<0);
 if(!missing.length){if(P.size!==27)return false;stats.candidate={points:[...P],trail};return true;}
 // Prefer heavily repeated differences. Reverse direction indices to avoid relying on discovery order.
 missing.sort((a,b)=>b[1].length-a[1].length||b[0]-a[0]);
 let choices=null,selected=null;
 const pool=P.size===27?[...P]:U;
 for(const [d,G]of missing){
   if(choices&&((G.length===1&&choices.length<60)||choices.length<=1))break;
   const [x,y]=G[0],M=[];
   for(const z of pool){
     const line=lineFacts(det,x,y,z);if(!line)continue;
     const need=new Set();let valid=true;
     for(const [a,b]of G){
       const q=minus(line.t,sum(a,b));if(!allowed[q]||q===a||q===b){valid=false;break;}
       if(!P.has(q)){need.add(q);for(const t of imp[q]||[])if(!P.has(t))need.add(t);}
     }
     if(valid&&P.size+need.size<=27&&[...need].every(q=>allowed[q]))M.push({line,need:[...need]});
   }
   if(!M.length)return false;
   if(!choices||M.length<choices.length){choices=M;selected=d;}
 }
 for(const {line,need}of choices){
   const next=det.slice();for(const q of line.dirs)next[q]=line.t;
   if(branch([...P,...need],next,[...trail,[selected,line.t]],stats))return true;
 }
 return false;
}
fs.mkdirSync(outputDir,{recursive:true});
const groups=new Map();
for(const x of input.required_points)for(const y of input.required_points){
  const dir=minus(x,y);if(!dir||dir!==rep[dir]||initial[dir]>=0)continue;
  if(!groups.has(dir))groups.set(dir,[]);groups.get(dir).push([x,y]);
}
function rootChoice(dir,pairs){
  const [x,y]=pairs[0],opts=[];
  for(let t=0;t<N;t++){
    const det=initial.slice(),extra=[];
    let ok=true;
    for(const [a,b]of pairs){
      const z=minus(t,sum(a,b)),f=allowed[z]&&lineFacts(det,a,b,z);
      if(!f){ok=false;break;}for(const s of f.dirs)det[s]=t;extra.push(z);
    }
    if(ok&&new Set([...input.required_points,...extra,...extra.flatMap(q=>imp[q]||[])]).size<=27)opts.push(t);
  }
  return {dir,pairs,opts};
}
const choices=[...groups].filter(([,pairs])=>pairs.length>=2).map(([d,pairs])=>rootChoice(d,pairs));
choices.sort((a,b)=>a.opts.length-b.opts.length||a.dir-b.dir);
const {dir,pairs,opts}=choices[0];
const manifest={dir,pairs,opts,evaluated:2187,prior_domains:[sourceFile,implicationsFile,...maskFiles].map(f=>[f.split('/').pop(),sha(fs.readFileSync(f))])};
fs.writeFileSync(outputDir+'/domain.json',JSON.stringify(manifest)+'\n');
console.log('root',dir,pairs,'compatible',opts.length);
for(const t of opts.filter(t=>t>=Number(beginArg)&&t<Number(endArg))){
 const path=outputDir+'/t-'+t+'.json';if(fs.existsSync(path))continue;
 const det=initial.slice(),more=[];
 for(const [a,b]of pairs){const q=minus(t,sum(a,b));const f=lineFacts(det,a,b,q);assert(f);for(const s of f.dirs)det[s]=t;more.push(q);}
 const stats={visited:0,candidate:null};
 const found=branch([...input.required_points,...more],det,[[dir,t]],stats);
 const result={t,visited:stats.visited,candidate:stats.candidate,excluded:!found,ambient_completion_proved:false};
 fs.writeFileSync(path+'.part',JSON.stringify(result)+'\n');fs.renameSync(path+'.part',path);
 if(stats.visited>=10000||found)console.log(t,stats.visited,found);
}
