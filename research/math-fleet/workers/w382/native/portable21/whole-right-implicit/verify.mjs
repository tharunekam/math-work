import {readFile} from 'node:fs/promises';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {cap23} from '../row-search/verify.mjs';

export function certificateFree(cap,cuts=3) {
  function compressEven(x) {
    x &= 0x55555555;
    x = (x | (x >>> 1)) & 0x33333333;
    x = (x | (x >>> 2)) & 0x0f0f0f0f;
    x = (x | (x >>> 4)) & 0x00ff00ff;
    return (x | (x >>> 8)) & 0xffff;
  }
  return (near,far)=>{
    if(cap[near]+cap[far]<=19)return true;
    if(cuts>=2&&cap[near+(far%2)*2**22]+cap[far>>>1]<=19)return true;
    return cuts>=3&&cap[compressEven(near)+2048*compressEven(far)]+
       cap[compressEven(near>>>1)+2048*compressEven(far>>>1)]<=19;
  };
}
export function decoded(bytes) {
  const out=[];let prior=0,delta=0,power=1;
  for(const b of bytes){delta+=(b&127)*power;if(b&128){power*=128;continue;}
    if(delta<=0||prior+delta>=2**45)throw Error('invalid gap');
    prior+=delta;out.push(prior);delta=0;power=1;}
  if(power!==1)throw Error('truncated gap');
  return out;
}

const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
export async function loadIncremental(searchPath) {
  const source=await readFile(searchPath);
  if(digest(source)!=='ff143038fa615e08ad5927d98759cdc78c7b1298136773aa13e3fc7bac34c98a')throw Error('incremental source mismatch');
  return (await import(pathToFileURL(resolve(searchPath)))).incremental;
}
if(process.argv[1] && pathToFileURL(resolve(process.argv[1])).href===import.meta.url) {
  const [wordsPath,searchPath]=process.argv.slice(2);
  if(!wordsPath||!searchPath)throw Error('usage: node verify.mjs PATH/words.b64 PATH/incremental.mjs [--compare-every-inclusion]');
  const armored=await readFile(wordsPath,'utf8');
  const data=Buffer.from(armored.trim(),'base64');
  if(digest(data)!=='68740a7ef29147f93a467caa613a878ec74b00d7d058a89bc7b97f03b303a481')throw Error('physical words mismatch');
  const words=decoded(data);
  if(words.length!==33840)throw Error('wrong number of physical roots');
  const incremental=await loadIncremental(searchPath);
  const cap=cap23(),compare=process.argv.includes('--compare-every-inclusion');
  for(const cuts of compare?[3]:[3,2,1]){
    const result=incremental(words,12,certificateFree(cap,cuts));
    if(result.fails||2*result.leaves-result.nodes!==words.length)throw Error('incomplete physical search');
    if(compare&&result.compared!==result.nearBranches+result.farBranches)throw Error('unverified inclusion');
    console.log(JSON.stringify({cuts,...result}));
  }
}
