import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {enumerateRank} from "./rank17-replay.mjs";

function extensionsWithFour(suffixes) {
  const cores = [];
  for (let c = 0; c < 4096; c++) {
    if (c.toString(2).replaceAll('0','').length !== 4) continue;
    if ([1,2,3].some(d => c & (c >>> d) & (c >>> (2*d)) & (c >>> (3*d)))) continue;
    cores.push(c);
  }
  const all = (1n << BigInt(cores.length)) - 1n;
  const forbids = new Map();
  function prohibited(mask) {
    if (!forbids.has(mask)) {
      let word=0n;
      for (let i=0;i<cores.length;i++) if ((cores[i]&mask)===mask) word|=1n<<BigInt(i);
      forbids.set(mask,word);
    }
    return forbids.get(mask);
  }
  const cross=[];
  for(let d=1;3*d<45;d++) for(let p=0;p<12 && p+3*d<45;p++){
    let prefix=0, tail=0n;
    for(let k=0;k<4;k++){const j=p+k*d;if(j<12)prefix|=1<<j;else tail|=1n<<BigInt(j-12)}
    if(tail)cross.push([tail,prohibited(prefix)]);
  }
  const mapping=new Map(),supportCount=new Array(cores.length).fill(0);
  const extensions=[],signatures=new Map(),byCount={};
  for(const n of suffixes) {
    const tail=BigInt(n);
    let unavailable=0n;
    for(const [points,classes] of cross) if((tail&points)===points) unavailable|=classes;
    const available=all^unavailable;
    let group=mapping.get(available);
    if(group===undefined){group=[];for(let i=0;i<cores.length;i++)if(available>>BigInt(i)&1n)group.push(i);mapping.set(available,group)}
    signatures.set(available,(signatures.get(available)??0)+1);
    byCount[group.length]=(byCount[group.length]??0)+1;
    for(const i of group){const word=Number(tail<<12n)+cores[i];extensions.push(word);supportCount[i]++}
  }
  extensions.sort((a,b)=>a-b);
  for(const n of extensions){const word=BigInt(n);for(let d=1n;3n*d<45n;d++)if(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d)))throw Error('nonfree extension '+word)}
  if(new Set(extensions).size!==extensions.length)throw Error('duplicate');
  return {cores,extensions,supportCount,groups:mapping.size,empty:signatures.get(0n)??0,byCount,crossing:cross.length};
}

function read(path) {
  return JSON.parse(readFileSync(new URL(path,import.meta.url),"utf8"));
}
function reverse45(value) {
  let w=BigInt(value), flipped=0n;
  for(let i=0;i<45;i++) {flipped=(flipped<<1n)|(w&1n);w>>=1n}
  return flipped;
}

export {extensionsWithFour};
import {fileURLToPath} from 'node:url';
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const rank17 = read("./rank-17.json").words;
  const rank18 = read("../midpoint-three/lean/catalogues.json").suffix18;
  const rank19 = enumerateRank(33,19).words;
  assert.equal(rank19.length,6);
  assert.equal(enumerateRank(33,20).words.length,0);
  const families=[rank17,rank18,rank19].map(extensionsWithFour);
  const groups=new Map(families[0].cores.map(c=>[c,[]]));
  for(const [i,family] of families.entries()) for(const w of family.extensions) {
    groups.get(w%4096).push([String(w),21+i,reverse45(w)]);
  }
  let verified=0;
  for(let start=0;start<477;start+=80){
    const path="../midpoint-four-five/pop4-"+String(start).padStart(3,"0")+".json";
    for(const prior of read(path).records){
      const group=groups.get(prior.pattern).sort((a,b)=>a[2]<b[2]?-1:1).map(a=>a.slice(0,2));
      assert.equal(group.length,prior.selector_count);
      const digest=createHash("sha256").update(JSON.stringify(group)).digest("hex");
      assert.equal(digest,prior.selector_sha256);
      verified++;
    }
  }
  assert.equal(verified,477);
  assert.deepEqual(families.map(f=>f.extensions.length),[61914,286,0]);
  console.log(JSON.stringify({per_rank:families.map(f=>f.extensions.length),verified_prefix_hashes:verified}));
}
