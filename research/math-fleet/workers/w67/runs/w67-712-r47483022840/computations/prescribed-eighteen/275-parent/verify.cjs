'use strict';
const fs=require('node:fs'),path=require('node:path');
function closedDouble(words){
 const n=15,T=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)T.push(1<<i|1<<j|1<<k);
 const pc=new Uint8Array(1<<n);for(let i=1;i<pc.length;i++)pc[i]=pc[i>>1]+(i&1);
 let flags=0,accepted=0,least=100,samples=[],forcedEdges={};
 for(let ord=0;ord<words.length;ord++){const K=T.filter((_,i)=>words[ord][i]==='1');if(K.length!==275)throw Error('input');
 const link=Array.from({length:n},()=>new Uint16Array(n));for(let m of K){for(let xx=m;xx;xx&=xx-1){let a=xx&-xx,rest=m^a,b=rest&-rest,c=rest^b;link[31-Math.clz32(a)][31-Math.clz32(b)]|=c;link[31-Math.clz32(a)][31-Math.clz32(c)]|=b;}}
 for(let z=0;z<n;z++)for(let D=0;D<32768;D++)if(!(D&1<<z)&&pc[D]===8){flags++;let Y=32767^D^1<<z,ob=0,inside=0;for(let ii=D;ii;ii&=ii-1){const a=ii&-ii,i=31-Math.clz32(a);for(let jj=(ii^a)&link[z][i];jj;jj&=jj-1){const j=31-Math.clz32(jj&-jj);inside++;if(link[i][j]&Y)ob++;}}
 least=Math.min(least,ob);if(!ob){accepted++;forcedEdges[inside]=(forcedEdges[inside]||0)+1;if(samples.length<10)samples.push([ord,z,D]);}}
 }return {parents:words.length,flags,accepted,least,forcedEdges,samples};
}
const words=fs.readFileSync(path.join(__dirname,'ordinary275.txt'),'utf8').trim().split(/\s+/);
const r=closedDouble(words);
if(r.parents!==8||r.flags!==360360||r.accepted!==162||r.forcedEdges[6]!==162)throw Error('closure counts');
console.log(JSON.stringify({parents:r.parents,flags:r.flags,closed:r.accepted,forcedEdges:r.forcedEdges}));
