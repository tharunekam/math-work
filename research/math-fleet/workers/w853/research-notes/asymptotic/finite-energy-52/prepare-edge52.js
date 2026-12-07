"use strict";
const fs=require('node:fs');
function once(s,from,to){if(s.split(from).length!==2)throw Error('edge source marker '+from);return s.replace(from,to);}
for(const [src,out,num,den] of [['primitive-assignment','edge-assignment',3,5],['primitive-assignment65','edge-assignment65',13,20]]){
 let s=fs.readFileSync(src+'.js','utf8');
 s=once(s,'let best=new Float64Array(k),peak=0,tops=0;','const eg=require("./edge-gram52").context(n,L,g);let best=new Float64Array(k),peak=0,tops=0;');
 const start=s.indexOf('const reward=new Int32Array'),end=s.indexOf('   for(let e=0;e<edges.length;e+=3)',start);
 if(start<0||end<start)throw Error('edge driver span');
 s=s.slice(0,start)+'const reward=eg.layer(i,keys,next,edges,'+num+','+den+');for(const w of reward)tops=Math.max(tops,Math.abs(w));for(const v of next)peak=Math.max(peak,eg.used(i,v).p);\n'+s.slice(end);
 s=once(s,'const u=best[a+h]+s[h];','const u=best[a+h]+s[h]+reward[e/3];');
 s=once(s,'for(let j=0;j<next.length;j++)for(let h=0;h<k;h++)b[j*k+h]+=reward[j];','');
 fs.writeFileSync(out+'.js',s);
}
