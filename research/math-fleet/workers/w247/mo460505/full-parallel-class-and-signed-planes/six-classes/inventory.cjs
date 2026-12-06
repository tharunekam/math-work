#!/usr/bin/env node
'use strict';
const fs=require('node:fs'), assert=require('node:assert/strict');
const triples=fs.readFileSync(process.argv[2],'utf8').trim().split(/\r?\n/).map(s=>s.trim().split(/\s+/).map(Number));
const n=133,table=new Int16Array(n*n).fill(-1);
for(const row of triples)for(let i=0;i<3;i++)for(let j=0;j<i;j++){
  const a=row[i],b=row[j],c=row[3-i-j];assert.equal(table[a*n+b],-1);table[a*n+b]=table[b*n+a]=c;
}
const planes=new Set(), histogram={},points=new Uint8Array(14),seen=new Uint32Array(n);let tag=0;
for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
  tag++;points[0]=a;points[1]=b;points[2]=c;seen[a]=seen[b]=seen[c]=tag;let size=3;
  hull:for(let i=0;i<size;i++)for(let j=0;j<i;j++){
    const q=table[points[i]*n+points[j]];
    if(q>=0&&seen[q]!==tag){seen[q]=tag;points[size++]=q;if(size===14)break hull;}
  }
  histogram[size]=(histogram[size]||0)+1;
  if(size===13){
    let complete=true;
    for(let i=0;complete&&i<size;i++)for(let j=0;j<i;j++)if(table[points[i]*n+points[j]]<0){complete=false;break;}
    if(complete)planes.add(Array.from(points.slice(0,size)).sort((x,y)=>x-y).join(','));
  }
}
const exterior=[...planes].filter(s=>!s.startsWith('0,')).length;
assert.equal(planes.size,102);assert.equal(exterior,2);assert.equal(tag,383306);
process.stdout.write(JSON.stringify({checkedTriples:tag,cappedHullSizes:histogram,actualSteinerPlanes:planes.size,exterior},null,2)+'\n');
