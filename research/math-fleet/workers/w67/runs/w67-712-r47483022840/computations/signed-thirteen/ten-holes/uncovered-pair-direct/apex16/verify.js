"use strict";
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const assert = require("node:assert/strict");
const wd = path.resolve(__dirname,"../../../../");
const words = name => fs.readFileSync(path.join(wd, name),"utf8").trim().split(/\s+/);
const data = name => zlib.gunzipSync(fs.readFileSync(path.join(wd,name)));
function profiles(words,n){const triples=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)triples.push(1<<a|1<<b|1<<c);return words.map((word,id)=>{if(word.length!==triples.length)throw Error("wrong length");const edges=triples.filter((_,i)=>word[i]==="1");const degree=Array.from({length:n},(_,i)=>edges.filter(t=>t>>i&1).length);const set=new Set(edges);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){const q=1<<a|1<<b|1<<c|1<<d;if([a,b,c,d].every(v=>set.has(q^(1<<v))))throw Error("found tetrahedron");}return {id,size:edges.length,degree,max:Math.max(...degree)};});}
function findPairMin(words,n){
 const out=[],hist={},t=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)t.push([a,b,c]);
 for(const [id,w] of words.entries()){const cnt=Array.from({length:n},()=>Array(n).fill(0));let e=0;for(let i=0;i<t.length;i++)if(w[i]==="1"){const [a,b,c]=t[i];cnt[a][b]++;cnt[a][c]++;cnt[b][c]++;e++;}let min=n,pair=[];for(let b=1;b<n;b++)for(let a=0;a<b;a++){if(cnt[a][b]<min){min=cnt[a][b];pair=[a,b]}}hist[min]=(hist[min]||0)+1;out.push({id,e,min,pair});}return {hist,out};
}
const ordinary273=data("sixteen/ordinary273-generation/ordinary273.txt.gz").toString("ascii").trim().split(/\s+/);
const packed=data("ordinary-seventeen/markstrom-335.gz");
assert.equal(packed.length,958*70);
const ordinary335=Array.from({length:958},(_,i)=>Array.from({length:560},(_,j)=>String((packed[70*i+(j>>3)]>>(j&7))&1)).join(""));
const all={};
for(const [e,rows] of [[273,ordinary273],[274,words("sixteen/ordinary336-exclusion/ordinary274.txt")],[275,words("sixteen/ordinary336-exclusion/ordinary275.txt")]]) {
  const result=profiles(rows,15);assert(result.every(p=>p.size===e));
  const histogram={};for(const p of result) histogram[p.max]=(histogram[p.max]||0)+1;
  all[e]=histogram;
}
const pairs=findPairMin(ordinary335,16);assert(pairs.out.every(v=>v.e===335));
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"receipt.json"),"utf8"));
for(const e of [273,274,275])assert.deepEqual(all[e],expected["e"+e+"_maximum_degrees"]);
assert.deepEqual(pairs.hist,expected.e335_minimum_pair_codegrees);
console.log(JSON.stringify({maximum_degrees:all,minimum_pair_degrees:pairs.hist}));
