"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const read = file => fs.readFileSync(path.join(__dirname,file));
const readWords = file => read(file).toString("ascii").trim().split(/\s+/);
function checkWitness(w){const {n,pair,size,degree,edges}=w;const set=new Set(edges),P=(1<<pair[0])|(1<<pair[1]);if(new Set(pair).size!==2||set.size!==size||edges.length!==size||edges.filter(x=>(x&P)===P).length!==degree)throw Error("Inconsistent mark or count");for(const e of edges){if(e>=1<<n||e<=0||e.toString(2).replaceAll('0','').length!==3)throw Error("Invalid edge");}for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){const q=1<<a|1<<b|1<<c|1<<d;if([a,b,c,d].every(v=>set.has(q^(1<<v))))throw Error("Tetrahedron");}return size;}
function pairProfile(words,n){const triangles=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)triangles.push([a,b,c]);const hist=Array(n-1).fill(0),first=Array(n-1).fill(null),families=Array(n-1).fill(0);for(const [index,w] of words.entries()){const degrees=Array.from({length:n},()=>Array(n).fill(0));for(const [i,[a,b,c]] of triangles.entries())if(w[i]==="1"){degrees[a][b]++;degrees[a][c]++;degrees[b][c]++;}const seen=new Set;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const d=degrees[a][b];hist[d]++;seen.add(d);if(first[d]===null)first[d]=[index,a,b];}for(const d of seen)families[d]++;}return {hist,first,families};}
function linkIndependence(words,n){const ts=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)ts.push([a,b,c]);const powers=Array(1<<(n-1)).fill(0);for(let i=1;i<powers.length;i++)powers[i]=powers[i&(i-1)]+1;const hist={};for(const w of words){const m=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<ts.length;i++)if(w[i]==="1"){const [a,b,c]=ts[i];m[a][b]|=1<<c;m[a][c]|=1<<b;m[b][a]|=1<<c;m[b][c]|=1<<a;m[c][a]|=1<<b;m[c][b]|=1<<a;}for(let z=0;z<n;z++){const v=Array.from({length:n},(_,i)=>i).filter(i=>i!==z);const adj=v.map(i=>v.reduce((s,x,j)=>s|((m[z][i]>>x&1)<<j),0));const indep=Array(1<<v.length).fill(false);indep[0]=true;let k=0;for(let s=1;s<indep.length;s++){const t=s&(s-1),i=31-Math.clz32(s&-s);indep[s]=indep[t]&&!(adj[i]&t);if(indep[s])k=Math.max(k,powers[s]);}hist[k]=(hist[k]??0)+1;}}return hist;}
function singleOutsiderBound(m, register, linkCaps) {
  const c = m-1;
  const pairSlots = c*(c-1)/2 + 2*c;
  const previous = register[m-1];
  const bounds = [];
  for (let alpha=0;alpha<=c;alpha++) {
    // A centre adjacent to no pair of an independent alpha-set misses C(alpha,2) pairs.
    const linkDegree = c*(c-1)/2 - alpha*(alpha-1)/2;
    let ordinary = Math.min(register[m], previous+linkDegree);
    for (const [minimumIndependent, cap] of linkCaps) {
      if (alpha >= minimumIndependent) ordinary = Math.min(ordinary,cap);
    }
    bounds.push(pairSlots + ordinary + alpha);
  }
  return Math.max(...bounds);
}
const pin = JSON.parse(read("witnesses.json").toString("utf8"));
const lower = pin.order16.map(checkWitness);
assert.deepEqual(pin.order16.map(w=>w.degree),Array.from({length:15},(_,i)=>i));
assert.equal(checkWitness(pin.one_outsider15),269);
const binary = zlib.gunzipSync(read("../ordinary-seventeen/markstrom-335.gz"));
assert.equal(binary.length,958*70);
const words = Array.from({length:958},(_,i) =>
  Array.from({length:560},(_,j) => String((binary[70*i+(j>>3)]>>(j&7))&1)).join(""));
const pairs = pairProfile(words,16);
assert.deepEqual(pairs.hist,[0,0,0,0,0,4799,12387,15569,15607,35346,31252,0,0,0,0]);
const high14 = readWords("../sixteen/ordinary336-exclusion/ordinary220.txt");
const high13 = readWords("../sixteen/ordinary336-exclusion/ordinary174.txt");
assert.equal(high14.length,286);
assert.equal(high13.length,138);
assert.deepEqual(linkIndependence(high14,14),{4:371,5:3633});
assert.deepEqual(linkIndependence(high13,13),{4:791,5:1003});
const ordinary = {12:136,13:174,14:220};
const one16 = singleOutsiderBound(14,ordinary,[[6,219],[7,217],[8,214]]);
const one15 = singleOutsiderBound(13,ordinary,[[6,173],[7,171],[8,168]]);
assert.equal(one16,329);
assert.equal(one15,269);
const upper = Array.from({length:15},(_,c)=>Math.min(330+c,335, c>10?334:335));
upper[13]=one16;
upper[14]=220+14*15/2;
assert(lower.every((size,c)=>size<=upper[c]));
console.log(JSON.stringify({lower,upper,pairHistogram:pairs.hist,oneOutsider15:one15}));
