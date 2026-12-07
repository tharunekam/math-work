'use strict';
const {execFileSync}=require('node:child_process');
const {gunzipSync}=require('node:zlib');
const repo=process.argv[2]||'.';
const read=sha=>execFileSync('git',['-C',repo,'cat-file','blob',sha],{maxBuffer:24000000});
const rep=gunzipSync(read('5babb9d9c0c33a2d8198e511813d7b8a7dfeb01f'));
const idx=JSON.parse(read('b1a1f098a7e8226c2af5bab3b2843253bec565df'));
const end=read('147f74a7713b79ee1b19a599e153a61480db199b');
if(rep.length!==21357*102||idx.length!==5486||new Set(idx).size!==5486||end.length!==3685*102)throw Error('484 dimensions');
const oct=Array.from({length:256},(_,b)=>Array.from({length:8},(_,k)=>b>>k&1).join(''));
const word=(buf,i)=>Array.from(buf.subarray(102*i,102*i+102),x=>oct[x]).join('');
const w484=idx.map(i=>word(rep,i)).concat(Array.from({length:3685},(_,i)=>word(end,i)));
const families=[w484,gunzipSync(read('263470ef8d81a4399c1f280f2994a9ce19b49e9b')).toString().trim().split(/\s+/),read('316c2becc8bcc4192c8d9f8a5391c0882a59e0f6').toString().trim().split(/\s+/)];
const pc=new Uint8Array(1<<18);for(let i=1;i<pc.length;i++)pc[i]=pc[i>>1]+(i&1);
function retune(word,n,c){
 const f=[],rows=Array.from({length:n},()=>new Uint32Array(n));
 for(let i=0,k=0;i<n;i++)for(let j=i+1;j<n;j++)for(let l=j+1;l<n;l++,k++)if(word[k]==='1'){const s=1<<i|1<<j|1<<l;f.push(s);for(const [a,b,d] of [[i,j,l],[i,l,j],[j,l,i]]){rows[a][b]|=1<<d;rows[b][a]|=1<<d;}}
 let best=0,win;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
 const r=1<<a|1<<b,V=(1<<n)-1^r,g=rows[a].map((m,i)=>m&rows[b][i]&V),deg=g.map(m=>pc[m]),edges=deg.reduce((s,i)=>s+i,0)/2;
 function test(O,saved){const E=f.length-pc[rows[a][b]]+c-edges+saved;if(E>best){best=E;win=[a,b,O];}}
 for(let ii=V;ii;ii&=ii-1){const i=ii&-ii,x=31-Math.clz32(i);for(let jj=ii^i;jj;jj&=jj-1){const j=jj&-jj,y=31-Math.clz32(j),saved=deg[x]+deg[y]- +!!(g[x]&j);
 if(c===14){test(i|j,saved);continue;}for(let kk=jj^j;kk;kk&=kk-1){const k=kk&-kk,z=31-Math.clz32(k);test(i|j|k,saved+deg[z]- +!!(g[x]&k)- +!!(g[y]&k));}}}
 }return {best,win};
}
function build(word,a,b,O){
 const es=new Set(),n=18,r=1<<a|1<<b,V=262143^r^O;
 for(let i=0,k=0;i<n;i++)for(let j=i+1;j<n;j++)for(let l=j+1;l<n;l++,k++){const e=1<<i|1<<j|1<<l;if(word[k]==='1'&&(e&r)!==r)es.add(e);}
 for(let ii=V;ii;ii&=ii-1){const i=ii&-ii;es.add(i|r);for(let jj=ii^i;jj;jj&=jj-1){const j=jj&-jj;if(es.has(1<<b|i|j))es.delete(1<<a|i|j);}}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){const q=1<<i|1<<j|1<<k|1<<l;if([i,j,k,l].every(t=>es.has(q^1<<t)))throw Error('K4');}
 return {n,pair:[a,b],degree:V.toString(2).split('1').length-1,edges:[...es].sort((a,b)=>a-b),size:es.size};
}
const sizes=[[483,480],[483,479],[482,477]];
for(let i=0;i<3;i++){let words=families[i];if(words.length!==[9171,823,16][i])throw Error('size');
 for(let k=0;k<2;k++){let size=0,witness;for(let j=0;j<words.length;j++){const w=words[j];if(w.length!==816||w.split('1').length-1!==484+i)throw Error('bad word');const x=retune(w,18,13+k);if(x.best>size){size=x.best;witness=[j,...x.win];}}
 const [ord,a,b,O]=witness,actual=build(words[ord],a,b,O);if(size!==sizes[i][k]||actual.size!==size||actual.degree!==13+k)throw Error('mismatch');
 console.log(JSON.stringify({tier:484+i,models:words.length,degree:13+k,size,witness,fourSets:3060}));}}
const fixed=build(w484[13],0,13,448);if(fixed.degree!==13||fixed.size!==483)throw Error('483 witness');
if(process.argv.includes('--emit-483'))console.log(JSON.stringify(fixed));
