'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');const original=function originalWindow(guard,budget,kind){
 const N=278, edges=[],cells=[],CW=Math.ceil(N/32);
 for(let d=1;16*d<N;d++)for(let a=0;a+16*d<N;a++)cells.push(Array.from({length:17},(_,i)=>a+i*d));
 cells.push(Array.from({length:15},(_,i)=>i+261));const pair=Array.from({length:N},()=>[]); for(let d=1;d<=139;d++){let a=278-2*d,b=278-d;pair[a].push(b);pair[b].push(a)} const count=cells.length,EW=Math.ceil(count/32),inc=new Uint32Array(N*EW),masks=new Uint32Array(count*CW),third=Array.from({length:N*N},()=>[]);
 for(let x=0;x<N;x++)for(let y=0;y<N;y++)if(x!==y){let r=third[x*N+y];for(let z of [2*x-y,2*y-x, (x+y)%2? -1:(x+y)>>1])if(z>=0&&z<N)r.push(z)}
 for(let i=0;i<count;i++)for(const x of cells[i]){masks[i*CW+(x>>5)]|=1<<(x&31);inc[x*EW+(i>>5)]|=1<<(i&31)}
 const S=Array.from({length:90},()=>({b:new Uint32Array(CW),n:new Uint32Array(EW),r:[]})),rt=S[0];rt.n.fill(-1);if(count%32)rt.n[EW-1]=2**(count%32)-1;
 function paint(s,x){for(const z of pair[x])s.b[z>>5]|=1<<(z&31);for(let w=0;w<EW;w++)s.n[w]&=~inc[x*EW+w];for(const y of s.r)for(const z of third[x*N+y])s.b[z>>5]|=1<<(z&31);s.r.push(x)}
 for(const x of [276,277,...guard.filter(v=>v<0).map(v=>-v-1)])rt.b[x>>5]|=1<<(x&31);for(const v of guard.filter(v=>v>0)){let x=v-1;if(rt.b[x>>5]&(1<<(x&31)))throw Error('conflicting seeds');paint(rt,x)}
 const pc=v=>{v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return (((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
 const rank=new Int32Array(count);for(let i=0;i<count;i++){let id=i+1;if(kind===0)rank[i]=i;else {id^=kind*104729;id=Math.imul(id^id>>>16,0x45d9f3b);id=Math.imul(id^id>>>16,0x45d9f3b);rank[i]=(id^id>>>16)>>>1}}
 if(kind===-1){const sc=new Int32Array(N),assigned=new Set(rt.r);for(let x=0;x<N;x++){if(assigned.has(x)||(rt.b[x>>5]&(1<<(x&31)))){sc[x]=-1;continue}let ns=S[1];ns.b.set(rt.b);ns.n.set(rt.n);ns.r=rt.r.slice();paint(ns,x);let z=0;for(let k=0;k<EW;k++){let bits=ns.n[k];while(bits){let t=bits&-bits,i=k*32+31-Math.clz32(t);bits^=t;let n=0;for(let w=0;w<CW;w++){n+=pc(masks[i*CW+w]&~ns.b[w]);if(n>=4)break}if(n<4)z+=[32768,256,16,1][n]}}sc[x]=z}let rating=cells.map((e,i)=>{let ts=e.map(x=>sc[x]).filter(t=>t>=0);return [i,ts.length?0:1,ts.length?-Math.min(...ts):0,ts.length?-ts.reduce((a,b)=>a+b,0)/ts.length:0]});rating.sort((a,b)=>a[1]-b[1]||a[2]-b[2]||a[3]-b[3]||b[0]-a[0]);rating.forEach(([i],ix)=>rank[i]=ix);}
 const perm=Array.from({length:count},(_,i)=>i).sort((a,b)=>rank[a]-rank[b]);const ordered=perm.map(i=>cells[i]);cells.splice(0,count,...ordered);inc.fill(0);masks.fill(0);for(let i=0;i<count;i++){rank[i]=i;for(const x of cells[i]){masks[i*CW+(x>>5)]|=1<<(x&31);inc[x*EW+(i>>5)]|=1<<(i&31)}}rt.n.fill(-1);if(count%32)rt.n[EW-1]=2**(count%32)-1;for(const x of rt.r)for(let w=0;w<EW;w++)rt.n[w]&=~inc[x*EW+w];
 let tape=new Uint16Array(budget),num=0,leaves=0,model=null,capped=false;
 function go(depth){if(num>=budget){capped=true;return}if(depth>=89)throw Error('depth');let s=S[depth],best=-1,minimum=99,score=2147483647;
  outer:for(let k=0;k<EW;k++){let bits=s.n[k];while(bits){let t=bits&-bits;let i=k*32+31-Math.clz32(t);bits^=t;let sz=0;for(let w=0;w<CW;w++){sz+=pc(masks[i*CW+w]&~s.b[w]);if(sz>minimum)break}if(sz<minimum||(sz===minimum&&rank[i]<score)){best=i;minimum=sz;score=rank[i];if(!sz)break outer}}}
  if(best<0){model=s.r.map(x=>x+1);return}tape[num++]=perm[best]+1;if(!minimum){leaves++;return}
  for(const x of cells[best]){let bit=1<<(x&31),wi=x>>5;if(s.b[wi]&bit)continue;let n=S[depth+1];n.b.set(s.b);n.n.set(s.n);n.r=s.r.slice();paint(n,x);go(depth+1);if(model||capped)return;s.b[wi]|=bit}
 }
 let start=Date.now();go(0);const out={N,guard,budget,kind,num,leaves,capped,model,seconds:(Date.now()-start)/1000};
 if(!capped&&!model){const chars='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/',a=new Uint8Array(tape.buffer,0,num*2),chunks=[];let str='';for(let i=0;i<a.length;i+=3){let z=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);str+=chars[z>>>18]+chars[(z>>>12)&63]+(i+1<a.length?chars[(z>>>6)&63]:'=')+(i+2<a.length?chars[z&63]:'=');if(str.length>=25000){chunks.push(str);str=''}}chunks.push(str);out.wordsB64=chunks.join('');}
 return out
};const spec=JSON.parse(fs.readFileSync(process.argv[2]));const answer=original(spec.guard,Number(process.argv[3]),-1);if(!answer.wordsB64){console.log(JSON.stringify(answer));process.exit(1)}const raw=Buffer.from(answer.wordsB64,'base64');fs.writeFileSync(process.argv[4],raw);console.log(answer.num,crypto.createHash('sha256').update(raw).digest('hex'));
