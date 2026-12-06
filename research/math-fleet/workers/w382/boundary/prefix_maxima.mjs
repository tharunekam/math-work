import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import { maskCapacities } from '../census/catalogue_search.mjs';

function popcount(word) {
  word -= (word >>> 1) & 0x55555555;
  word = (word & 0x33333333) + ((word >>> 2) & 0x33333333);
  word = (word + (word >>> 4)) & 0x0f0f0f0f;
  return (word * 0x01010101) >>> 24;
}


function boundaryPrefixMax({start=0,stop=2**22, ceiling=22, floor=19, recordWitness=false}, capTable) {
  const depth=22, width=45, rest=width-depth, full=2**rest-1;
  const byThird=Array.from({length:rest},()=>[]), initial=[];
  for(let d=1;3*d<width;d++)for(let a=0;a+3*d<width;a++){
    const c=a+2*d,e=a+3*d;
    if(e<depth)continue;
    let needPrefix=0,needTail=0;
    for(const p of [a,a+d,c]) if(p<depth)needPrefix|=1<<p;else needTail|=1<<(p-depth);
    const row=[needPrefix,needTail,1<<(e-depth)];
    if(c<depth)initial.push(row);else byThird[c-depth].push(row);
  }
  const valid=(p)=>{for(let d=1;3*d<depth;d++)if(p&(p>>>d)&(p>>>(2*d))&(p>>>(3*d)))return false;return true};
  const out=new Uint8Array(stop-start), counts=Array(ceiling+1).fill(0);
  const tails=recordWitness ? new Uint32Array(stop-start) : null;
  let nodes=0,freePrefixes=0;
  for(let pre=start;pre<stop;pre++){
    if(!valid(pre))continue;
    freePrefixes++;
    const base=popcount(pre);
    if(base+14<floor)continue;
    let bans=0;
    for(const [need,,last] of initial)if((pre&need)===need)bans|=last;
    const rules=byThird.map(rs=>rs.filter(([need])=>(pre&need)===need));
    let best=floor-1,bestTail=0;
    function visit(rem,chosen,count) {
      nodes++;
      if(count>best){best=count;bestTail=chosen;}
      if(best===ceiling||count+popcount(rem)<=best)return;
      if(count+capTable[rem&0xfffff]+popcount(rem>>>20)<=best ||
         count+capTable[rem>>>3]+popcount(rem&7)<=best)return;
      const bit=rem&-rem,index=31-Math.clz32(bit);
      let keep=rem^bit;
      const next=chosen|bit;
      for(const [,test,ban] of rules[index])if((next&test)===test)keep&=~ban;
      visit(keep,next,count+1);
      if(best<ceiling)visit(rem^bit,chosen,count);
    }
    visit(full&~bans,0,base);
    if(best>=floor){out[pre-start]=best;counts[best]++;if(tails)tails[pre-start]=bestTail;}
  }
  const result={maxima:out,counts,nodes,freePrefixes};
  return tails ? {...result,tails} : result;
}

function projectionSummary(maxima) {
  const size=2**22, bits=Array.from({length:4},()=>new Uint8Array(size));
  const attainable=[0,0,0,0], upward=[0,0,0,0];
  for(let p=0;p<size;p++)for(let k=19;k<=maxima[p];k++){bits[k-19][p]=1;attainable[k-19]++;}
  for(const v of bits){
    for(let step=1;step<size;step*=2)
      for(let base=0;base<size;base+=2*step)
        for(let j=base+step;j<base+2*step;j++)v[j]|=v[j-step];
  }
  for(let k=0;k<4;k++) for(const x of bits[k]) upward[k]+=x;
  return {bits,attainable,upward};
}
function numericTriple() {
  const full=2**22-1, rows=[];
  for(let d=1;d<=22;d++) rows.push([2**(45-d),2**(45-2*d),2**Math.max(0,45-3*d),Math.max(0,3*d-45)]);
  return (w)=>{
    let mask=0;
    for(const [one,two,three,shift] of rows){
      mask|=Math.floor(w/one)&Math.floor(w/two)&(Math.floor(w/three)<<shift);
    }
    return mask&full;
  };
}
function checkIndependent(maxima, samples) {
  // Enumerate every internally free subset of the final 23 sites once.
  const suffixes=Array.from({length:24},()=>[]);
  for (let w=0; w<2**23; w++) {
    let ok=true;
    for(let d=1;3*d<23;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){ok=false;break;}
    if(ok)suffixes[popcount(w)].push(w);
  }
  const cross=[];
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    if(a>=22||a+3*d<22)continue;
    let left=0,right=0;
    for(const p of [a,a+d,a+2*d,a+3*d])if(p<22)left|=1<<p;else right|=1<<(p-22);
    cross.push([left,right]);
  }
  const answer=[];
  for(const p of samples){
    let invalid=false;
    for(let d=1;3*d<22;d++)if(p&(p>>>d)&(p>>>(2*d))&(p>>>(3*d)))invalid=true;
    const forbidden=cross.filter(([l])=>(p&l)===l).map(x=>x[1]).sort((a,b)=>popcount(a)-popcount(b));
    let best=0,witness=null,examined=0;
    if(!invalid)for(let wanted=22;wanted>=19;wanted--){
      const need=wanted-popcount(p);
      for(const w of (suffixes[need]||[])){
        examined++;
        let ok=true;
        for(const row of forbidden)if((w&row)===row){ok=false;break;}
        if(!ok)continue;
        best=wanted;witness=p+2**22*w;break;
      }
      if(witness!==null)break;
    }
    if(best!==maxima[p])throw Error('independent discrepancy at '+p+': '+best+' <> '+maxima[p]);
    if(witness!==null){
      const x=BigInt(witness);
      for(let d=1n;3n*d<45n;d++)if(x&(x>>d)&(x>>(2n*d))&(x>>(3n*d)))throw Error('invalid physical witness');
    }
    answer.push([p,best,witness,examined]);
  }
  return {suffix_populations:suffixes.map(a=>a.length),sample_records:answer,total_checked:answer.reduce((a,b)=>a+b[3],0)};
}

export { boundaryPrefixMax, numericTriple, popcount, projectionSummary };

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const reference = JSON.parse(readFileSync(new URL('prefix-maxima.json', import.meta.url)));
  const independent = JSON.parse(readFileSync(new URL('prefix-maxima-independent.json', import.meta.url)));
  const original = readFileSync(new URL('../census/population22.u64le',import.meta.url));
  assert.equal(createHash('sha256').update(original).digest('hex'),'cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0');
  const words = Array.from({length:265779}, (_,j)=>Number(original.readBigUInt64LE(8*j)));
  const projections = new Set(words.map(w=>w%2**22));
  const caps = maskCapacities(20);
  const maxima = new Uint8Array(2**22);
  const solver = {free:0,nodes:0,counts:[0,0,0,0],parts:0};
  for (let start=0;start<maxima.length;start+=65536) {
    const r = boundaryPrefixMax({start, stop:start+65536},caps);
    maxima.set(r.maxima,start);
    solver.free+=r.freePrefixes;
    solver.nodes+=r.nodes;
    solver.parts++;
    for(let k=19;k<=22;k++)solver.counts[k-19]+=r.counts[k];
  }
  for(let p=0;p<maxima.length;p++)assert.equal(maxima[p]===22,projections.has(p));
  const {bits,attainable,upward} = projectionSummary(maxima);
  const numericBan = numericTriple(),survivors=[0,0,0,0];
  for(const word of words){
    const w=BigInt(word);
    let expected=0n;
    for(let d=1n;d<=22n;d++)expected|=(w<<d)&(w<<(2n*d))&(w<<(3n*d));
    const b=numericBan(word);
    assert.equal(b, Number(expected>>45n));
    for(let k=0;k<4;k++)survivors[k]+=bits[k][(2**22-1)^b];
  }
  const report={k:[19,20,21,22],maxima_digest:createHash('sha256').update(maxima).digest('hex'),
    exact_prefixes:attainable,upward_indices:upward,whole22_survivors:survivors,solver};
  assert.deepEqual(report,reference);
  const sampled=checkIndependent(maxima,independent.sample_records.map(row=>row[0]));
  assert.deepEqual(sampled,independent);
  console.log(JSON.stringify({report, sampled_prefixes:sampled.sample_records.length,
    independent_suffixes_checked:sampled.total_checked}));
}
