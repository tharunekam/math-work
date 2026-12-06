import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {lowerBound,prepare,rankSlice,weighted} from "./replay.mjs";

// Merge the two clipped-prefix streams. The sign applying on [previous,next)
// is the sum of the as-yet unconsumed event coefficients, including the
// multiplicity of full segments. Zero coefficients require no popcount.
function joined(words,size,offset,w,a,u,v,positive,negative,stats){
  let firstP=lowerBound(positive,u),firstN=lowerBound(negative,u);
  let lastP=lowerBound(positive,v)-1,lastN=lowerBound(negative,v)-1;
  const wholeP=firstP-lowerBound(positive,a),wholeN=firstN-lowerBound(negative,a);
  const length=n=>Math.floor((Math.floor(w/n)+1)/2)-offset;
  if(stats){
    const oldP=wholeP?size:lastP>=firstP?length(positive[firstP]):0;
    const oldN=wholeN?size:lastN>=firstN?length(negative[firstN]):0;
    stats.old_bits+=oldP+oldN;stats.rows++;stats.old_queries+=Math.max(0,lastP-firstP+1)+Math.max(0,lastN-firstN+1)+(wholeP?1:0)+(wholeN?1:0);
  }
  let previous=0,value=0;
  let active=wholeP-wholeN+Math.max(0,lastP-firstP+1)-Math.max(0,lastN-firstN+1);
  function advance(next){
    if(next<previous||next>size)throw Error("Order or bounds");
    if(active&&next!==previous){
      if(stats){stats.new_bits+=next-previous;stats.new_queries++;}
      if(words)value+=active*rankSlice(words,previous,next);
    }
    previous=next;
  }
  let nextP=lastP<firstP?Infinity:length(positive[lastP]);
  let nextN=lastN<firstN?Infinity:length(negative[lastN]);
  while(lastP>=firstP||lastN>=firstN){
    let next=Math.min(nextP,nextN);
    advance(next);
    while(lastP>=firstP&&nextP===next){active--;lastP--;nextP=lastP<firstP?Infinity:length(positive[lastP]);}
    while(lastN>=firstN&&nextN===next){active++;lastN--;nextN=lastN<firstN?Infinity:length(negative[lastN]);}
  }
  if(active!==wholeP-wholeN)throw Error("Incorrect terminal coefficient");
  advance(size);
  return value;
}

function blockValue(prepared, offset, size, stats, numberCheck) {
  const words = new Uint32Array(Math.ceil(size / 32)).fill(0xffffffff);
  const excess = (32 - size % 32) % 32;
  words[words.length - 1] >>>= excess;
  let signed = 0;
  const firstOdd = 2 * offset + 1;
  for (const prime of prepared.primes) {
    const { p, w, a, positive, negative } = prime;
    if (Math.floor(w / firstOdd) <= p) break;
    if (p >= 17) {
      const cut = t => Math.max(a, Math.min(prepared.y + 1, Math.floor(w / (2 * t + 1)) + 1));
      const u = cut(offset + size);
      const v = cut(offset);
      const joinedValue=joined(numberCheck?words:null,size,offset,w,a,u,v,positive,negative,stats);
      if(numberCheck){
        const separateValue=weighted(words,size,offset,w,a,u,v,positive)-weighted(words,size,offset,w,a,u,v,negative);
        if(separateValue!==joinedValue)throw Error("Signed streams disagree");
      }
      signed+=joinedValue;
    }
    const first = ((p - firstOdd % p) * ((p + 1) / 2)) % p;
    if(numberCheck)for (let j = first; j < size; j += p) words[j >>> 5] &= ~(1 << (j & 31));
  }
  if (!Number.isSafeInteger(signed)) throw Error('nonintegral or oversized result');
  return signed;
}


export function measure(endpoint, rows, first, after, checkNumbers) {
  const primeRows=prepare(endpoint), output=[];
  for(let i=first;i<after;i++){
    const row=rows[i],start=row.end-row.length*row.blocks;
    const stats={rows:0,old_queries:0,new_queries:0,old_bits:0,new_bits:0};
    let delta=0;
    for(let j=0;j<row.blocks;j++)delta+=blockValue(primeRows,start+j*row.length,row.length,stats,checkNumbers);
    if(checkNumbers && delta!==row.delta)throw Error("Original signed checkpoint differs at "+i);
    output.push({row:i,start,end:row.end,blocks:row.blocks,stats,delta:checkNumbers?delta:null});
  }
  return output;
}

if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
  const points=JSON.parse(readFileSync(new URL("./checkpoints.json",import.meta.url),"utf8"));
  const endpoint=Number(process.argv[2]),first=Number(process.argv[3]??0);
  const after=Number(process.argv[4]??points[endpoint].length);
  console.log(JSON.stringify(measure(endpoint,points[endpoint],first,after,process.argv.includes("--check"))));
}
