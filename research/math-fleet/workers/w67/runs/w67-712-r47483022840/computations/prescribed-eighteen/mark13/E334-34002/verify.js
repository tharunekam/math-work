"use strict";
const fs=require('node:fs'),p=require('node:path'),assert=require('node:assert/strict'),cp=require('node:child_process'),K=require('./ordinary-core.js');
function fastFlag(M,oo,hered){const {fac,degree,q}=M,V=M.V,mask=oo.reduce((s,j)=>s|1<<j,0),N=V.filter(v=>!(mask>>v&1)),cap=2*q-478-oo.reduce((s,i)=>s+degree[i],0),delta=N.map(i=>degree[i]-61);if(cap+(hered?1:0)<0||delta.some(x=>x<0))return null;const [u,v,w]=oo.map(x=>1<<x),nn=N.map(i=>{const p=1<<i;return N.map(j=>{const m=p|1<<j;return j===i?0:fac[m|u]|(fac[m|v]<<1)|(fac[m|w]<<2);});}),pp=[[0,1],[0,2],[1,2]],pair=[3,5,6],no=[u|v,u|w,v|w].map(p=>N.map(i=>fac[p|1<<i]));
return {q,N,oo,nn,no,pp,pair,ooo:fac[mask],cap,delta,mu:oo.map(v=>degree[v]),get inside(){const t=[];for(let i=0;i<13;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(fac[1<<N[i]|1<<N[j]|1<<N[k]])t.push([i,j,k]);return t;}};
}
function unpackWords(r,start,len){const w=[];for(let row=start;row<start+len;row++){let s='';for(const b of r.subarray(row*70,row*70+70))for(let j=0;j<8;j++)s+=b>>j&1;w.push(s);}return w;}
function run334(words,first,stop,F){const stats={bases:0,outsiders:0,coarse:0,coverNodes:0,coverLeaves:0,colCalls:0,colNodes:0,satCalls:0,satNodes:0,timedout:0,success:0},detail=[],pending=[];
for(let idx=first;idx<stop;idx++){const m=F.markModel(16,words[idx-first]);let subtotal=[0,0,0,0,0,0,0,0];for(let t=0;t<m.triples.length;t++){stats.outsiders++;const flag=F.fastFlag(m,m.triples[t],true);if(!flag)continue;subtotal[0]++;
 let tout=false,success=false;const result=F.checkCover(flag,{hered:true,level:2,limit:300000,terminal:(f,B)=>{subtotal[3]++;
 const c=F.colouredSpokes(f,B,true,150000,(g,r,h)=>{subtotal[5]++;const z=F.colourNN(g,r,h,150000);subtotal[6]+=z.nodes;return z;});subtotal[4]+=c.nodes;
 if(c.timeout){tout=true;return true;}if(c.accept){success=true;pending.push({idx,t,flag:flag.oo,col:c});return true;}return false;}});
 subtotal[1]+=result.nodes;subtotal[2]+=result.leaves;if(result.timeout||tout){subtotal[7]++;pending.push({idx,t,timeout:true});}if(success)stats.success++;
 }
 for(const [j,k]of['coarse','coverNodes','coverLeaves','colCalls','colNodes','satCalls','satNodes','timedout'].entries())stats[k]+=subtotal[j];
 stats.bases++;detail.push(subtotal);}return {first,stop,stats,detail,pending};}
K.fastFlag=fastFlag;const repo=process.argv[2]||'.',get=id=>cp.execFileSync('git',['-C',repo,'cat-file','blob',id],{maxBuffer:2200000});
const raw=Buffer.concat(['c02e145323cd13d75d0102d90750d1cc12243007','3a64e47547c5643b396f6e18aa7aa2365a5fa32f'].map(get)),stats={},details=[];assert.equal(raw.length,20560*70);
for(let i=0;i<20560;i+=100){const n=Math.min(100,20560-i),z=run334(unpackWords(raw,i,n),i,i+n,K);for(const [k,v]of Object.entries(z.stats))stats[k]=(stats[k]||0)+v;details.push(...z.detail);assert.equal(z.pending.length,0);}
const read=f=>JSON.parse(fs.readFileSync(p.join(__dirname,f),'utf8'));assert.deepEqual(stats,read('receipt.json'));assert.deepEqual(details,read('per-family.json'));console.log(JSON.stringify(stats));
