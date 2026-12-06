"use strict";

function check(b) {
  if (!b) throw Error("headroom certificate failed");
}

function pop(x) {
  let n = 0;
  for (; x; x &= x-1) n++;
  return n;
}

function seed(v) {
  let star = 0;
  for (let i=0; i<4; i++) {
    const low=v % (1<<i), high=(v>>(i+1))<<i;
    star |= ((0xe7dbe77e >>> (8*i+low+high)) & 1) << i;
  }
  return star;
}

function upperSmall() {
  const stars = [];
  for (let x=0; x<8; x++) {
    const a=x&1, b=(x>>1)&1;
    stars.push((b ? 0:1) + 2 + ((1-(a^b))<<2));
  }
  const edgeId=(x,i)=>4*i + x % (1<<i) + ((x>>(i+1))<<i);
  const oddMask=stars.reduce((bits,s,x)=>{
    for(let i=0;i<3;i++) if(!(x & (1<<i)) && (s & (1<<i))) bits |= 1<<edgeId(x,i);
    return bits;
  },0);
  const all=(1<<12)-1;
  check(pop(oddMask)===8);
  const geom=[];
  for(let x=0;x<8;x++)for(let i=0;i<3;i++)for(let j=i+1;j<3;j++) {
    if(x&((1<<i)|(1<<j))) continue;
    geom.push([edgeId(x,i),edgeId(x,j),edgeId(x^(1<<i),j),edgeId(x^(1<<j),i)]);
  }
  function rotate(x,t){return ((x<<t)|(x>>(3-t)))&7;}
  function orbit(mask) {
    const result=[];
    for(let t=0;t<3;t++) for(let h=0;h<8;h++) if(pop(h)%2===0) {
      let bits=0;
      for(let x=0;x<8;x++) for(let i=0;i<3;i++)
        if(!(x&(1<<i)) && ((mask>>edgeId(x,i))&1)) {
          bits |= 1<<edgeId(rotate(x,t)^h,(i+t)%3);
        }
      result.push(bits);
    }
    return result;
  }
  function accumulate(masks,repetitions,loads) {
    for(const s of masks) for(let e=0;e<12;e++) loads[e]+=repetitions*((s>>e)&1);
  }
  const plus=orbit(oddMask), minus=orbit(all^oddMask);
  let inputCount=0, rowChecks=0, zeroReserve=0;
  for(let input=0;input<4096;input++) {
    const e=pop(input);
    if(e<5||e>7)continue;
    const source=Array(12).fill(0), output=Array(12).fill(0);
    accumulate(orbit(input),8,source);
    const j=48*Math.abs(e-6), L=96-j;
    accumulate(e>=6?plus:minus,j/12,output);
    for(let z=0;z<12;z++)check(source[z]-output[z]===L/2);
    if(j===0)zeroReserve++;
    accumulate([oddMask,all^oddMask],L/2,output);
    for(let z=0;z<12;z++)check(source[z]===output[z]);
    for(const child of [...(j?(e>=6?plus:minus):[]),oddMask,all^oddMask])
      for(const f of geom){check(f.reduce((s,t)=>s+((child>>t)&1),0)%2===1);rowChecks++;}
    inputCount++;
  }
  return {dimension:3, copies:96, inputCount, zeroTemplateSlots:zeroReserve, physicalCounts:12*inputCount, oddSquareChecks:rowChecks};
}

function lowerCases(n) {
  const size=2**n, d=(n+Math.sqrt(n))/2;
  const a=new Uint16Array(size);
  for(let v=0;v<size;v++) {
    if(n===4)a[v]=seed(v);
    else {
      const blocks=Array.from({length:4},(_,i)=>(v>>(4*i))&15);
      const parityWord=blocks.reduce((s,z,i)=>s+((pop(z)&1)<<i),0);
      const outer=seed(parityWord);
      a[v]=blocks.reduce((s,z,i)=>s+((seed(z)^((outer&(1<<i))?0:15))<<(4*i)),0);
    }
    check(pop(a[v])===d);
  }
  const original=a.slice(), pairs=[], negative=[];
  let used=0;
  for(let i=0;i<n;i++)if(!((used|a[0])&(1<<i))) {
    const u=1<<i;
    let j=0;
    while(j<n && ((used&(1<<j)) || !(a[u]&(1<<j))))j++;
    if(j===n)continue;
    check(i!==j);
    const v=u^(1<<j);
    a[0]^=u; a[u]^=u|(1<<j); a[v]^=1<<j;
    pairs.push([i,j]); negative.push(v); used|=v;
  }
  const k=pairs.length;
  check(k>=Math.ceil((n-d)/2));
  let edgeCount=0, flips=0;
  const squares=[0,0,0,0,0];
  for(let x=0;x<size;x++) {
    check(pop(a[x])===d+(x===0?k:0)-(negative.includes(x)?1:0));
    for(let i=0;i<n;i++) {
      const b=1<<i;if(x&b)continue;
      check((a[x]&b)===(a[x^b]&b));
      edgeCount+=+!!(a[x]&b); flips+=+!!((a[x]^original[x])&b);
      for(let j=i+1;j<n;j++){const c=1<<j;if(x&c)continue;
        const count=g=>+!!(g[x]&b)+ +!!(g[x]&c)+ +!!(g[x^b]&c)+ +!!(g[x^c]&b);
        check(count(original)%2===1);squares[count(a)]++;
      }
    }
  }
  check(flips===2*k);check(edgeCount===size*d/2);
  const shifts=[0];for(const u of negative) shifts.push(...shifts.map(x=>x^u));
  for(let x=0;x<size;x++)check(shifts.reduce((s,h)=>s+pop(a[x^h]),0)===d*shifts.length);
  return {n,d,pairs,edgeCount,editedPhysicalEdges:flips,modifiedFaceHistogram:squares,
    exactDegreeFlatteningCopies:shifts.length, coveredOutputCopyLower:2**k};
}

function disjointPrefix() {
  const allowed = new Uint16Array(16), pack=new Uint8Array(1<<16);
  for(let i=1;i<16;i++)for(let j=1;j<16;j++)if(!(i&j))allowed[i]|=1<<j;
  for(let s=1;s<65536;s++){
    const first=31-Math.clz32(s&-s), rest=s^(1<<first);
    pack[s]=first ? Math.max(pack[rest],1+pack[rest & allowed[first]]) : pack[rest];
  }
  let paths=0,tight=0;
  for(let s=1;s<65536;s++){
    let minimum=16;
    for(let x=0;x<16;x++)if(s&(1<<x)){
      let candidates=0,branches=0,leaf=0;
      for(let y=0;y<16;y++)if(y!==x && (s&(1<<y))){
        const diff=x^y;candidates|=1<<diff;leaf|=diff&-diff;
      }
      branches=pop(leaf);
      check(pack[candidates]<=branches);
      minimum=Math.min(minimum,pack[candidates]);paths++;
    }
    check(pop(s)>=2**minimum);if(pop(s)===2**minimum)tight++;
  }
  return {sets:65535,paths,tight};
}

// For one fixed target, every state is described by its Hamming distance.
// These integer dynamic programs allow an adversarial collection of k disjoint
// two-bit masks to be selected anew at each time and at each distance.
function endpointWalkChecks() {
  let laws=0, states=0, nontrivial=0;
  for(const n of [16,32,64,128,256]){
    for(const k of [4,8,16,32,64,128]){
      if(2*k>n)continue;
      let ways=Array(n+1).fill(0n);ways[0]=1n;
      for(let t=1;t<=Math.min(8,k/2);t++){
        const next=Array(n+1).fill(0n);
        for(let h=0;h<=Math.min(n,2*t);h++){
          let maximum=0n;
          for(let a=0;a<=Math.min(k,Math.floor(h/2));a++){
            for(let b=0;b<=Math.min(k-a,h-2*a);b++){
              const c=k-a-b;
              if(b+2*c>n-h)continue;
              const w=BigInt(a)*(ways[h-2]||0n)+BigInt(b)*ways[h]+BigInt(c)*(ways[h+2]||0n);
              if(w>maximum)maximum=w;
              laws++;
            }
          }
          next[h]=maximum;
          const limit=(4n*BigInt(2*t)*BigInt(k))**BigInt(t);
          check(maximum*maximum<=limit);
          if(limit<BigInt(k)**BigInt(2*t)) nontrivial++;
          states++;
        }
        ways=next;
      }
    }
  }
  return {admissibleTransitionLaws:laws, optimalPointMassTests:states, boundsStrictlyBelowOne:nontrivial};
}

console.log(JSON.stringify({nearSquareMixtures:upperSmall(),endpoint:[4,16].map(lowerCases),prefixBound:disjointPrefix(),adversarialWalk:endpointWalkChecks()},null,2));
