"use strict";
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),zlib=require('node:zlib'),assert=require('node:assert/strict'),crypto=require('node:crypto');
const {makeMarked172}=require('./whole-rows'),r=require('./receipt.json'),run=makeMarked172();
const data=zlib.gunzipSync(cp.execFileSync('git',['-C',process.argv[2],'cat-file','blob',r.e133],{maxBuffer:10*1024*1024}));
const T=[];for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)T.push([i,j,k]);const rows=[],stats={flags:0,nodes:0,rows:0};
for(let pos=0;pos<data.length;pos+=221){assert.equal(data[pos+220],10);const w=data.toString('ascii',pos,pos+220),e=w.split('1').length-1;if(e<133||e>135)continue;
 const p=new Uint8Array(12),g=Array.from({length:12},()=>new Uint16Array(12));for(let i=0;i<220;i++)if(w[i]==='1'){const[a,b,c]=T[i];p[a]++;p[b]++;p[c]++;for(const[x,y,z]of[[a,b,c],[b,a,c],[a,c,b],[c,a,b],[b,c,a],[c,b,a]])g[x][y]|=1<<z;}
 const flags=[];for(let z=0;z<12;z++){function grow(S,V,k){if(k===5&&p[z]>=34)flags.push([z,S,1]);if(k===6){if(e===133&&p[z]>=29)flags.push([z,S,0]);return;}
 for(let m=V;m;m&=m-1){const b=m&-m,i=31-Math.clz32(b);grow(S|b,(m^b)&~g[z][i],k+1);}}grow(0,4095^(1<<z),0);}
 if(flags.length){const v=run(w,flags,s=>rows.push(s));for(const[k,n]of Object.entries(v))stats[k]+=n;}
}
assert.deepEqual(stats,r.regen.stats);const text=rows.sort().join('\n')+'\n';assert.equal(crypto.createHash('sha256').update(text).digest('hex'),r.regen.hash);assert.equal(text,fs.readFileSync(path.join(__dirname,'E172.txt'),'utf8'));console.log(JSON.stringify(stats));
