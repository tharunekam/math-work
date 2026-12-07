"use strict";

function bits(motif, shift, width) {
  let x=0n;
  for(let j=0;j<width;j++) if(motif[(j+shift)%motif.length]==="1") x|=1n<<BigInt(j);
  return x;
}

// A site's first bit is independent of the initial B at the same site.
// The tested target is therefore immediately to the east of the supplied word.
function blankAtTarget(word, width, sampleTimes) {
  let a=0n, b=word;
  const target=1n<<BigInt(width);
  for(let t=1;t<=sampleTimes[sampleTimes.length-1];t++) {
    a^=(a|b)<<1n;
    b^=a|(b<<1n);
    if(sampleTimes.includes(t) && (a&target)!==0n) return false;
  }
  return true;
}

function trim(words, width) {
  const high=1n<<BigInt(width-1);
  const mask=2n*high-1n;
  let live=new Set(words);
  const counts=[live.size];
  for(;;) {
    const next=new Set();
    for(const v of live) {
      const before=(v<<1n)&mask, after=v>>1n;
      if((live.has(before)||live.has(before|1n)) && (live.has(after)||live.has(after|high))) next.add(v);
    }
    counts.push(next.size);
    if(next.size===live.size) return {live,counts};
    live=next;
  }
}

function check(d, motifs) {
  const singles=[];
  for(let v=0;v<2**d;v++) if(blankAtTarget(BigInt(v),d,[d])) singles.push(BigInt(v));
  const first=trim(singles,d);
  let paths=[...first.live];
  for(let length=d;length<3*d;length++) {
    const next=[];
    for(const word of paths) {
      const end=word>>BigInt(length-d);
      const following=end>>1n, top=1n<<BigInt(d-1);
      if(first.live.has(following)) next.push(word);
      if(first.live.has(following|top)) next.push(word|(1n<<BigInt(length)));
    }
    paths=next;
  }
  const full=trim(paths.filter(w=>blankAtTarget(w,3*d,[d,2*d,3*d])),3*d);
  const expected=new Set();
  for(const m of motifs) for(let s=0;s<m.length;s++) expected.add(bits(m,s,3*d));
  if(expected.size!==full.live.size || [...full.live].some(w=>!expected.has(w))) throw new Error("Wrong core at lag "+d);
  const top=1n<<BigInt(3*d-1);
  for(const w of full.live) {
    if(Number(full.live.has(w>>1n))+Number(full.live.has((w>>1n)|top))!==1) throw new Error("Spatial branch");
  }
  for(const motif of motifs) {
    const n=motif.length, mask=(1n<<BigInt(n))-1n;
    const west=w=>((w<<1n)&mask)|(w>>BigInt(n-1));
    let a=0n,b=bits(motif,0,n);
    const seen=new Set();
    while(!seen.has(a+"/"+b)) {
      if(a!==0n) throw new Error("Later first track became nonblank");
      seen.add(a+"/"+b);
      for(let t=0;t<d;t++) { a^=west(a|b); b^=a|west(b); }
    }
  }
  return {lag:d,firstReturnCandidates:singles.length,firstReturnCore:first.live.size,
    compatibleLongWords:paths.length,simultaneousTrimCounts:full.counts,motifs};
}

const older=["0","1","01","10010"];
const results=[check(4,older),check(8,older),check(16,[...older,"0111","10010000"])];
console.log(JSON.stringify(results,null,2));
