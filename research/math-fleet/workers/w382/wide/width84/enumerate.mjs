import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

export function halfCatalogue(length, minimum=21, emit=null) {
  if(!Number.isInteger(length)||length<40||length>44)throw Error("use two halves of at most 22 sites");
  const cut=Math.ceil(length/2),size=2**cut,capacity=new Uint8Array(size);
  for(let w=1;w<size;w++){
    let legal=true;
    for(let d=1;3*d<cut;d++)if(w & (w>>>d) & (w>>>(2*d)) & (w>>>(3*d))){legal=false;break;}
    if(legal){let x=w,count=0;while(x){x&=x-1;count++}capacity[w]=count;}
  }
  for(let bit=1;bit<size;bit*=2)for(let block=0;block<size;block+=2*bit)
    for(let m=block+bit;m<block+2*bit;m++)if(capacity[m-bit]>capacity[m])capacity[m]=capacity[m-bit];
  const rows = Array.from({length}, () => []);
  for (let j = 0; j < length; j++) {
    for (let d = 1; j - 2*d >= 0 && j + d < length; d++) {
      let front = 0;
      let back = 0;
      for (const p of [j - 2*d, j - d]) {
        if (p < cut) front |= 1 << p;
        else back |= 1 << (p - cut);
      }
      const last = j + d;
      rows[j].push([front, back, last < cut ? 1 << last : 0,
                    last >= cut ? 1 << (last - cut) : 0]);
    }
  }
  const words = [];
  let nodes = 0;
  function visit(left, right, openL, openR, sizeL, sizeR) {
    nodes++;
    const roomL = Math.min(capacity[openL], capacity[left | openL] - sizeL);
    const roomR = Math.min(capacity[openR], capacity[right | openR] - sizeR);
    if (sizeL + sizeR + roomL + roomR < minimum) return;
    if (!(openL | openR)) {
      const word = left + right * 2**cut;
      const bits = BigInt(word);
      for (let d = 1n; 3n*d < BigInt(length); d++) {
        if (bits & (bits >> d) & (bits >> (2n*d)) & (bits >> (3n*d))) throw Error("enumerator emitted a progression");
      }
      if (emit) emit(word, sizeL + sizeR);
      else words.push([word, sizeL + sizeR]);
      return;
    }
    const lowBit = openL & -openL;
    const highBit = lowBit ? 0 : openR & -openR;
    const site = 31 - Math.clz32(lowBit || highBit) + (lowBit ? 0 : cut);
    let remainingL = openL ^ lowBit;
    let remainingR = openR ^ highBit;
    visit(left, right, remainingL, remainingR, sizeL, sizeR);
    for (const [l, r, banL, banR] of rows[site]) {
      if ((left & l) === l && (right & r) === r) {
        remainingL &= ~banL;
        remainingR &= ~banR;
      }
    }
    visit(left | lowBit, right | highBit, remainingL, remainingR,
          sizeL + Number(Boolean(lowBit)), sizeR + Number(Boolean(highBit)));
  }
  visit(0, 0, 2**cut - 1, 2**(length - cut) - 1, 0, 0);
  words.sort((a, b) => a[0] - b[0]);

  return {nodes,words};
}

function parityCatalogue42(){
  const half=21,full=(1<<half)-1,unique=new Map(),hist={},triples=Array.from({length:half},()=>[]),cross=[];
  const pop=w=>{let k=0;while(w){w&=w-1;k++}return k};
  for(let j=0;j<half;j++)for(let d=1;3*d<=j;d++)triples[j].push((1<<(j-d))|(1<<(j-2*d))|(1<<(j-3*d)));
  for(let d=1;3*d<42;d+=2)for(let a=0;a+3*d<42;a++){
    let even=0,odd=0;for(let j=0;j<4;j++){let p=a+j*d;if(p&1)odd|=1<<(p>>1);else even|=1<<(p>>1)}
    cross.push([even,odd]);
  }
  let nodes=0,roots=0,ordered=0;
  function physical(e,o){let word=0;for(let i=0;i<half;i++){word+=(e>>i&1)*2**(2*i)+(o>>i&1)*2**(2*i+1)}return word}
  function record(e,o,p){let w=physical(e,o),r=0;for(let i=0;i<42;i++){r=r*2+Math.floor(w/2**i)%2}ordered++;unique.set(w,p);unique.set(r,p)}
  for(let even=0;even<=full;even++){
    let count=pop(even);if(count<11)continue;
    let safe=true;for(let d=1;3*d<half;d++)if(even&even>>>d&even>>>(2*d)&even>>>(3*d)){safe=false;break}
    if(!safe)continue;roots++;
    const forbid=new Uint32Array(half);
    for(const [e,o]of cross)if((e&even)===e){const lo=o&-o,hi=o^lo;forbid[31-Math.clz32(lo)]|=hi;forbid[31-Math.clz32(hi)]|=lo}
    function visit(mask,open,qty){
      nodes++;if(qty+pop(open)+count<21)return;
      if(!open){record(even,mask,count+qty);return}
      let bit=open&-open,j=31-Math.clz32(bit),rest=open^bit;
      visit(mask,rest,qty);
      if(!triples[j].some(t=>(mask&t)===t))visit(mask|bit,rest&~forbid[j],qty+1);
    }
    visit(0,full,0);
  }
  const words=[...unique].sort((a,b)=>a[0]-b[0]);for(const [,k]of words)hist[k]=(hist[k]??0)+1;
  return {roots,cross_progressions:cross.length,nodes,ordered,populations:hist,words};
}

function digest(words){
  const raw=Buffer.alloc(8*words.length);
  words.forEach(([w],i)=>raw.writeBigUInt64LE(BigInt(w),8*i));
  return createHash('sha256').update(raw).digest('hex');
}
export function verifyDomain(){
  const evidence=JSON.parse(readFileSync(new URL('domain.json',import.meta.url),'utf8'));
  const prior=halfCatalogue(41),current=halfCatalogue(42);
  assert.equal(digest(prior.words),evidence.interval_order[0].uint64le_sha256);
  const second=parityCatalogue42();
  assert.deepEqual(second.words,current.words);
  const {words,...stats}=second;
  assert.deepEqual(stats,evidence.parity_order);
  assert.equal(digest(words),evidence.interval_order[1].uint64le_sha256);
  assert.equal(current.nodes,evidence.interval_order[1].nodes);
  return words;
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const words=verifyDomain();console.log(JSON.stringify({count:words.length,sha256:digest(words)}));
}
