import fs from 'node:fs';
import path from 'node:path';
import {inflateSync} from 'node:zlib';
import {fileURLToPath} from 'node:url';
import {N, add, sub, rep, neg, original, makeHullSearch, sha256} from '../positive-bare-search.mjs';

const parent=path.dirname(path.dirname(fileURLToPath(import.meta.url)));
let corpus=parent;
while(path.basename(corpus)!=='positive-323'){const before=corpus;corpus=path.dirname(corpus);if(before===corpus)throw Error('specimen archive not found')}
const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const [firstText,lastText,ledgerFile,oldFile,output]=process.argv.slice(2);
const first=Number(firstText),last=Number(lastText);
if(!ledgerFile||!oldFile||!output||!Number.isInteger(first)||!Number.isInteger(last)||first<130||last>3480||first>last)throw Error('usage: node conditional-positive.mjs FIRST LAST prepared-ledger.bin earlier-keys.json output.json');
const flags=fs.readFileSync(ledgerFile);
if(flags.length!==3481*N||sha256(flags)!=='1b8c63785ab6fa848447af43d4cf6cb23f6ac89bf3809e273b5a2bb3a2127fd1')throw Error('conditioned physical ledger SHA mismatch');
const seed=read(path.join(parent,'absolute-complete-3481.json'));
const mask=inflateSync(Buffer.from(seed.bitmask_zlib_base64,'base64'));
if(sha256(mask)!=='9fea842a67b5f8cd5791457c6a0046531d5f0d4fa423295d68f4411d58844cc6')throw Error('absolute census SHA mismatch');
const donor=read(path.join(corpus,'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-246581/second-family-native-252.json'));
let prev=0,z=0,scale=1;
for(let byte of Buffer.from(donor.conditional_keys_delta_LEB128,'base64')){
  z+=(byte&127)*scale;if(byte&128)scale*=128;else{
    prev+=z;z=0;scale=1;let d=Math.floor(prev/N),s=prev%N;
    for(let a of new Set([d,rep(add(d,s)),rep(sub(d,s))])){let j=a*N+s;mask[j>>3]|=1<<(j&7)}
  }
}
if(sha256(mask)!=='6dc692bc8df63058a055faffa12d494df5ff3995d725f38e0c9797a2aaa46459')throw Error('rooted signed census SHA mismatch');
const signs=original(read(path.join(corpus,'short-domain/direct-census.json')).sample_record);
for(let key of [246581,1651185,1701486,1987983,2114829]){
  let d=Math.floor(key/N),s=key%N;
  for(let a of [d,rep(add(d,s)),rep(sub(d,s))]){
    if(signs.has(a)&&signs.get(a)!==s)throw Error('root sign conflict');signs.set(a,s);
  }
}
const equivalent=[[327,2608,0],[341,527,1675],[1137,2782,1494],[1242,1305,0],[1362,226,248],[1620,226,0],[2290,689,0],[2629,2608,112],[3164,2347,784],[3332,33,79],[3352,33,101],[3386,527,1675]];
for(const [f,g,d] of equivalent)for(let x=0;x<N;x++)if(flags[f*N+x]!==flags[g*N+sub(x,d)])throw Error('translated marks no longer match');
const skip=new Set([226,527,578,689,1305,2347,2608,2782,...equivalent.map(e=>e[0])]);
const prior=read(oldFile);
if(!Array.isArray(prior)||new Set(prior).size!==prior.length||prior.some(h=>!Number.isInteger(h)||h<=0||h>=N*N))throw Error('invalid earlier key list');
const known=new Set([...prior,1819619,1819642]),cache=new Map,packets=[],keys=[];
for(let m=first;m<=last;m++){
  if(skip.has(m))continue;
  const result=makeHullSearch(flags.subarray(m*N,(m+1)*N),signs,mask,known,cache);
  result.receipt.mark=m;packets.push(result.receipt);for(let k of result.keys){known.add(k);keys.push(k)}
}
fs.writeFileSync(output,JSON.stringify({first,last,prior_mask:'6dc692bc8df63058a055faffa12d494df5ff3995d725f38e0c9797a2aaa46459',root:[246581,1651185,1701486,1987983,2114829],coordinates:sha256(flags),unprocessed_native_orientations:[1819619,1819642],keys:keys.sort((a,b)=>a-b),packets})+'\n',{flag:'wx'});
