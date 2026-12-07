import {readFile} from 'node:fs/promises';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {certificateFree,loadIncremental} from './verify.mjs';
import {cap23} from '../row-search/verify.mjs';

export function physicalZdd(manifest, bytes) {
  const N=manifest.root+1,low=new Uint32Array(N),high=new Uint32Array(N),count=new Uint32Array(N),bit=new Uint8Array(N);
  count[1]=1;
  let node=2;
  for(const layer of manifest.levels) {
    const end=layer.offset+layer.bytes;let cursor=layer.offset;
    function natural(){let result=0,multiplier=1;for(;;){
      if(cursor>=end||multiplier>2**28)throw Error("invalid ZDD varint");
      const b=bytes[cursor++];result+=(b&127)*multiplier;if(b<128)return result;multiplier*=128;}}
    for(let i=0;i<layer.nodes;i++,node++){
      const a=natural(),b=natural();if(a>=node||!b||b>=node)throw Error("nondecreasing ZDD edge");
      low[node]=a;high[node]=b;bit[node]=layer.bit;count[node]=count[a]+count[b];
    }
    if(cursor!==end)throw Error("ZDD layer length mismatch");
  }
  if(node!==N||count[manifest.root]!==8281508)throw Error("incorrect full root");
  return (from,to)=>{
    if(!(0<=from&&from<to&&to<=count[manifest.root]))throw Error("bad ordinal interval");
    const words=[];
    function visit(n,base,pos) {
      if(!n||pos>=to||pos+count[n]<=from)return;
      if(n===1){words.push(base);return;}
      visit(low[n],base,pos);
      visit(high[n],base+2**bit[n],pos+count[low[n]]);
    }
    visit(manifest.root,0,0);
    if(words.length!==to-from)throw Error("missing physical words");
    return words;
  };
}
const sha=data=>createHash('sha256').update(data).digest('hex');
const [zddDirectory,searchFile]=process.argv.slice(2);
if(!searchFile)throw Error('usage: node all.mjs PATH/left-zdd PATH/incremental.mjs [--range j] [--compare-every-inclusion]');
const encoded=await readFile(join(zddDirectory,'manifest.json'));
if(sha(encoded)!=='9f0d1aac4b9d6daa401d3866add50708e244297340256fd0e442515cb2f0dbd3')throw Error('ZDD manifest mismatch');
const manifest=JSON.parse(encoded),parts=[];
for(const entry of manifest.parts){
  const data=await readFile(join(zddDirectory,entry.file));
  if(sha(data)!==entry.sha256||data.length!==entry.bytes)throw Error('ZDD page mismatch');
  parts.push(data);
}
const domain=physicalZdd(manifest,Buffer.concat(parts));
const incremental=await loadIncremental(searchFile),classify=certificateFree(cap23(),3);
const ix=process.argv.indexOf('--range'),range=ix<0?null:Number(process.argv[ix+1]);
if(range!==null&&(!Number.isInteger(range)||range<0||range>=127))throw Error('invalid ordinal range');
let previous=-1;
const digest=createHash('sha256');
function population(n){n-=(n>>>1)&0x55555555;n=(n&0x33333333)+((n>>>2)&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
for(let j=range??0;j<(range===null?127:range+1);j++){
  const a=65536*j,b=Math.min(a+65536,8281508),words=domain(a,b);
  const packed=Buffer.alloc(8*words.length);
  for(let k=0;k<words.length;k++){
    const w=words[k],big=BigInt(w);
    if(w<=previous||population(w|0)+population(Math.floor(w/2**32))!==21)throw Error('ordering or population');
    for(let d=1n;d<=14n;d++)if(big&(big>>d)&(big>>(2n*d))&(big>>(3n*d)))throw Error('nonphysical left word');
    packed.writeBigUInt64LE(big,8*k);previous=w;
  }
  digest.update(packed);
  const r=incremental(words,12,classify);
  if(r.fails||2*r.leaves-r.nodes!==b-a)throw Error('incomplete physical range '+j);
  if(process.argv.includes('--compare-every-inclusion')&&r.compared!==r.nearBranches+r.farBranches)throw Error('incomplete inclusion checks');
  console.log(JSON.stringify({range:j,first:a,stop:b,...r}));
}
const fingerprint=digest.digest('hex');
if(range===null&&fingerprint!==manifest.population_source_sha256)throw Error('independent catalogue disagreement');
console.log(JSON.stringify({sorted_u64le_sha256:fingerprint}));
