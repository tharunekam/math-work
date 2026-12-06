'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),crypto=require('node:crypto');
const [order,threshold,input,rows,output]=process.argv.slice(2);
const {family,audit,pop}=require('./source.cjs'), words=fs.readFileSync(input,'utf8').trim().split(/\s+/);
const csv=fs.readFileSync(rows,'utf8').trim(),raw=csv?csv.split('\n'):[];
let last=-1;const selected=[];
for(const line of raw){
 const [id,...masks]=line.split('\t').map(Number);
 assert(Number.isInteger(id)&&id>last&&id<words.length);
 assert.equal(masks.length,Number(order)); assert.equal(masks.reduce((s,m)=>s+pop[m],0),Number(threshold));
 audit(family(Number(order),words[id]),masks);selected.push(words[id]);last=id;
}
const data=selected.length?selected.join('\n')+'\n':'';
fs.writeFileSync(output,data);
console.log(JSON.stringify({order:Number(order),threshold:Number(threshold),inputs:words.length,verified:raw.length,selected_sha256:crypto.createHash('sha256').update(data).digest('hex')}));
