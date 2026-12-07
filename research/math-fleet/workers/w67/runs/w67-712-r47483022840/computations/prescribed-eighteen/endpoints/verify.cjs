'use strict';
const {readFileSync}=require('node:fs');
const {execFileSync}=require('node:child_process');
const {gunzipSync}=require('node:zlib');
const {join}=require('node:path');
const root=process.argv[2]||'.';
const oid='0f77fd00f2ea3016a58c6b03f70e7f0fc2aa1abe';
const raw=gunzipSync(execFileSync('git',['-C',root,'cat-file','blob',oid]));
if(raw.length!==958*70) throw Error('unexpected catalogue size');
const words=[];
for(let i=0;i<raw.length;i+=70){
 let w='';for(const byte of raw.subarray(i,i+70))for(let b=0;b<8;b++)w+=String(byte>>b&1);
 if(w.split('1').length!==336)throw Error('catalogue edge count');words.push(w);
}
function ranks16(words){
 const T=[];for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++)T.push([a,b,c]);
 let hist={},first={},flags=[];
 for(let j=0;j<words.length;j++){const w=words[j],L=Array.from({length:16},()=>new Uint16Array(16));for(let k=0;k<T.length;k++)if(w[k]==='1'){const [a,b,c]=T[k];L[a][b]|=1<<c;L[a][c]|=1<<b;L[b][a]|=1<<c;L[b][c]|=1<<a;L[c][b]|=1<<a;L[c][a]|=1<<b;}
 for(let z=0;z<16;z++){let best=0,sel=0;function dfs(left,k,s){if(k>best){best=k;sel=s;}while(left){if(k+left.toString(2).split('1').length-1<=best)return;let b=left&-left;left^=b;dfs(left&~L[z][31-Math.clz32(b)],k+1,s|b);}}dfs(65535^(1<<z),0,0);hist[best]=(hist[best]||0)+1;if(!first[best])first[best]=[j,z,sel];if(best>=6)flags.push([j,z,best,sel]);}
 }return {hist,first,flags};
}
function verify(w) {
 const n=w.n,F=new Set(w.edges),r=w.pair.reduce((s,v)=>s|1<<v,0);
 if(F.size!==w.edges.length||F.size!==w.size)throw Error('edge cardinality');
 for(const m of F)if(m<=0||m>=1<<n||m.toString(2).split('1').length!==4)throw Error('nontriple');
 const c=w.edges.filter(e=>(e&r)===r).length;if(c!==w.degree)throw Error('codegree');
 let checked=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let d=b+1;d<n;d++)for(let e=d+1;e<n;e++){const m=1<<a|1<<b|1<<d|1<<e;if([a,b,d,e].every(v=>F.has(m^1<<v)))throw Error('tetrahedron');checked++;}
 return {vertices:n,edges:F.size,markedPair:w.pair,codegree:c,fourSets:checked};
}
const histogram=ranks16(words).hist;
if(histogram[5]!==7299||histogram[6]!==8029||Object.keys(histogram).length!==2)throw Error('independence ranks');
for(let s=0;s<=15;s++){
 let q=335;if(s>=7)q=334;if(s>=8)q=Math.min(q,Math.floor((275+8*272+7*269)/13));
 if(s>=9)q=Math.min(q,Math.floor((275+15*269)/13));q=Math.min(q,380-s*(s-1)/2);
 if(q+s>341)throw Error('support bound');
}
const witnesses=JSON.parse(readFileSync(join(__dirname,'witnesses.json'),'utf8')).map(verify);
if(witnesses.length!==2||witnesses[0].edges!==476||witnesses[0].codegree!==15||witnesses[1].edges!==471||witnesses[1].codegree!==16)throw Error('witness endpoints');
console.log(JSON.stringify({input:oid,histogram,witnesses,upper:[476,471]}));
