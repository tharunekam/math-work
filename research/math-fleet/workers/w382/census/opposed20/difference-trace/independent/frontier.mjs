export const FRONT_BITS = 22;
export const FRONT_SIZE = 2**FRONT_BITS;
export const FRONT_MASK = FRONT_SIZE-1;
export const HALF_WIDTH = 45;
export const POPULATION_ROWS = 8281508;
const U32 = 2**32;

export function population32(word) {
  word -= (word >>> 1) & 0x55555555;
  word = (word & 0x33333333) + ((word >>> 2) & 0x33333333);
  return (((word + (word >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function shifted(low,high,offset) {
  if (offset >= 32) return high >>> (offset-32);
  if (offset > 0) return (low >>> offset) | (high << (32-offset));
  if (offset < 0) return low << -offset;
  return low;
}

// Bit j is forbidden when the three lower indices of a four-term progression
// in the fixed half force the missing fourth site at position 45+j.
export function forbidden(word) {
  const low = word|0, high = Math.floor(word/U32);
  let result = 0;
  for (let d=1;d<=22;d++) {
    result |= shifted(low,high,45-d) & shifted(low,high,45-2*d) & shifted(low,high,45-3*d);
  }
  return result;
}

const reversed = new Uint16Array(32768);
for (let i=1;i<reversed.length;i++) reversed[i]=(reversed[i>>1]>>1)|((i&1)<<14);
export function reflect45(word) {
  return reversed[word%32768]*2**30 + reversed[Math.floor(word/32768)%32768]*32768 +
         reversed[Math.floor(word/2**30)];
}

function subsetSums(values) {
  for (let size=1;size<values.length;size*=2) {
    for (let first=0;first<values.length;first+=2*size) {
      for (let i=first;i<first+size;i++) values[i+size]+=values[i];
    }
  }
}

// Input chunks use unsigned little-endian base-128 gaps, with the initial
// predecessor and final physical word supplied by the immutable manifest.
export function buildIndex(manifest, readChunk) {
  const heads = new Int32Array(FRONT_SIZE).fill(-1);
  const next = new Int32Array(POPULATION_ROWS);
  const words = new Float64Array(POPULATION_ROWS);
  const facing = new Uint32Array(POPULATION_ROWS);
  const banCounts = new Uint32Array(FRONT_SIZE);
  const faceCounts = new Uint32Array(FRONT_SIZE);
  let ordinal = 0;
  for (const part of manifest.chunks) {
    const bytes = readChunk(part);
    if (ordinal!==part.first || bytes.length!==part.bytes) throw Error('chunk boundary: '+part.name);
    let word=part.prior, gap=0, place=1;
    for (const byte of bytes) {
      gap+=(byte&127)*place;
      if (byte&128) { place*=128; continue; }
      if (!gap) throw Error('zero gap');
      word+=gap; gap=0; place=1;
      const ban=forbidden(word), near=reflect45(word)%FRONT_SIZE;
      banCounts[ban]++; faceCounts[near]++;
      if (population32(FRONT_MASK^ban)>=6) {
        next[ordinal]=heads[ban];
        heads[ban]=ordinal;
      }
      words[ordinal]=word; facing[ordinal]=near; ordinal++;
    }
    if (ordinal!==part.stop || word!==part.last || gap || place!==1) throw Error('truncated chunk');
  }
  if (ordinal!==POPULATION_ROWS) throw Error('wrong population');
  subsetSums(banCounts); subsetSums(faceCounts);
  return {heads,next,words,facing,banCounts,faceCounts};
}

function buildCapacity() {
  const table=new Uint8Array(1<<20);
  for (let mask=0;mask<table.length;mask++) {
    let safe=true;
    for (let d=1;3*d<20;d++) {
      if (mask&(mask>>>d)&(mask>>>(2*d))&(mask>>>(3*d))) { safe=false;break; }
    }
    if (safe) table[mask]=population32(mask);
  }
  for (let size=1;size<table.length;size*=2)
    for (let offset=0;offset<table.length;offset+=2*size)
      for (let i=offset;i<offset+size;i++) table[i+size]=Math.max(table[i+size],table[i]);
  return table;
}

function progressionRules() {
  const early=[], extensions=Array.from({length:23},()=>[]);
  for (let d=1;3*d<45;d++) for (let a=0;a+3*d<45;a++) {
    if (a+3*d<22) continue;
    let front=0, prior=0;
    for (let k=0;k<3;k++) {
      const i=a+k*d;
      if (i<22) front|=1<<i; else prior|=1<<(i-22);
    }
    const end=1<<(a+3*d-22);
    if (a+2*d<22) early.push([front,end]);
    else extensions[a+2*d-22].push([front,prior,end]);
  }
  return {early,extensions};
}

export function scan(index,low,high,capacityLimit=300000) {
  if (!(0<=low && low<high && high<=FRONT_SIZE)) throw Error('invalid border range');
  const {heads,next,words,facing,banCounts,faceCounts}=index;
  const capacity=buildCapacity(), capMask=capacity.length-1;
  const {early,extensions}=progressionRules();
  const prerequisites=Array.from({length:23},()=>new Uint32Array(24));
  const forbiddenEnds=Array.from({length:23},()=>new Uint32Array(24));
  const ruleCounts=new Uint8Array(23);
  const leftIndices=new Uint32Array(capacityLimit),rightWords=new Float64Array(capacityLimit);
  const smallestSteps=Array(29).fill(0),menus=new Map();
  let border=0, expected=0, previous=-1, loaded=0;
  let indices=new Uint32Array(4096), nearWords=new Uint32Array(4096);
  let words20=0, reciprocalWords=0, forwardPairs=0, separateUpper=0, compared=0, pairs=0;
  let nodes=0,frontiers=0,checksum=0n;
  const mask64=(1n<<64n)-1n;

  function loadFacing() {
    if (previous===border) return;
    if (indices.length<expected) {
      indices=new Uint32Array(expected); nearWords=new Uint32Array(expected);
    }
    previous=border;loaded=0;
    const allowed=FRONT_MASK^border;
    for (let sub=allowed;;sub=(sub-1)&allowed) {
      for (let i=heads[sub];i!==-1;i=next[i]) {
        indices[loaded]=i; nearWords[loaded]=facing[i]; loaded++;
      }
      if (!sub) break;
    }
    if (loaded!==expected) throw Error('forward count mismatch');
  }

  function visitPhysical(tail) {
    words20++; forwardPairs+=expected;
    const right=border+FRONT_SIZE*tail, inward=reflect45(right), ban=forbidden(inward);
    const reverseUpper=faceCounts[FRONT_MASK^ban];
    if (!reverseUpper) return;
    reciprocalWords++; separateUpper+=Math.min(reverseUpper,expected);
    loadFacing(); compared+=loaded;
    let rightBits;
    for (let i=0;i<loaded;i++) {
      if (nearWords[i]&ban) continue;
      const ordinal=indices[i], left=words[ordinal];
      if (rightBits===undefined) rightBits=BigInt(right)<<45n;
      const whole=BigInt(left)|rightBits;
      let menu=0, first=0, start=0;
      for (let k=1n;k<=29n;k++) {
        const starts=whole&(whole>>k)&(whole>>(2n*k))&(whole>>(3n*k));
        if (!starts) continue;
        const d=Number(k);
        menu|=1<<(d-1);
        if (!first) {
          first=d;
          const lo=Number(starts&0xffffffffn)|0, hi=Number(starts>>32n);
          start=lo ? 31-Math.clz32(lo&-lo) : 63-Math.clz32(hi&-hi);
        }
      }
      if (!menu) throw Error('progression-free 41-point board');
      if (pairs===leftIndices.length) throw Error('range exceeds the row buffer');
      leftIndices[pairs]=ordinal;rightWords[pairs]=inward;pairs++;
      smallestSteps[first-1]++;
      checksum=(checksum+BigInt(left)+97n*BigInt(inward)+BigInt(193*start+first))&mask64;
      const seen=menus.get(menu);
      if (!seen) menus.set(menu,[1,left,inward]);
      else {
        seen[0]++;
        if (left<seen[1] || (left===seen[1]&&inward<seen[2])) {seen[1]=left;seen[2]=inward;}
      }
    }
  }

  function visit(live,chosen,need) {
    nodes++;
    if (!need) { visitPhysical(chosen); return; }
    if (population32(live)<need || capacity[live&capMask]+population32(live>>>20)<need ||
        capacity[live>>>3]+population32(live&7)<need) return;
    const bit=live&-live,i=31-Math.clz32(bit), other=live^bit, withBit=chosen|bit;
    let yes=other;
    for (let k=0;k<ruleCounts[i];k++) {
      const prior=prerequisites[i][k];
      if ((withBit&prior)===prior) yes&=~forbiddenEnds[i][k];
    }
    visit(other,chosen,need);
    visit(yes,withBit,need-1);
  }
  for (border=low;border<high;border++) {
    expected=banCounts[FRONT_MASK^border];
    if (!expected) continue;
    let safe=true;
    for (let d=1;3*d<22;d++) if (border&(border>>>d)&(border>>>(2*d))&(border>>>(3*d))) {
      safe=false;break;
    }
    if (!safe) continue;
    let blocked=0;
    for (const [pre,end] of early) if ((pre&border)===pre) blocked|=end;
    for (let i=0;i<23;i++) {
      let count=0;
      for (const [pre,prior,end] of extensions[i]) if ((pre&border)===pre) {
        if (count>=prerequisites[i].length) throw Error('rule capacity');
        prerequisites[i][count]=prior;forbiddenEnds[i][count++]=end;
      }
      ruleCounts[i]=count;
    }
    visit(((1<<23)-1)^blocked,0,20-population32(border)); frontiers++;
  }
  const order=Array.from({length:pairs},(_,i)=>i).sort((i,j)=>
    leftIndices[i]-leftIndices[j]||rightWords[i]-rightWords[j]);
  const bytes=new Uint8Array(16*pairs), view=new DataView(bytes.buffer);
  let prevLeft=-1,prevRight=-1;
  for (const [n,i] of order.entries()) {
    const l=words[leftIndices[i]],r=rightWords[i];
    if (prevLeft===l && prevRight===r) throw Error('duplicate physical row');
    view.setBigUint64(16*n,BigInt(l),true);view.setBigUint64(16*n+8,BigInt(r),true);
    prevLeft=l;prevRight=r;
  }
  const minimal=[];
  const ordered=[...menus.keys()].sort((a,b)=>population32(a)-population32(b)||a-b);
  for (const m of ordered) if (!minimal.some(row=>(row[0]&m)===row[0])) minimal.push([m,...menus.get(m)]);
  return {bytes,minimal,stats:{low,high,words20,revWords:reciprocalWords,forward:forwardPairs,
    separate:separateUpper,compared,nr:pairs,fp:checksum.toString(),bins:smallestSteps,
    states:nodes,rootN:frontiers,menus:menus.size,minimal_menus:minimal.length}};
}
