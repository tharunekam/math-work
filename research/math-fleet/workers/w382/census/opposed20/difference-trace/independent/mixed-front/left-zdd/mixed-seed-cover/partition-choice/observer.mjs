// Class 0 means either partition alone closes every possible footprint.
// Class 1 requires the first partition somewhere, class 2 the second, and
// class 3 has physical prefixes witnessing both directional requirements.
export function partitionObserver(){
  const counts={seeds:[0,0,0,0],words:[0,0,0,0],prefixes:[0,0,0,0]};
  const records=[];let current,onlyFirst,onlySecond,kind;
  function begin(seed){current=seed;onlyFirst=0;onlySecond=0;kind=0;}
  function prefix(p,x,y){
    if(x>=20&&y>=20)throw Error('both partitions open');
    const flag=(x>=20?2:0)|(y>=20?1:0);
    counts.prefixes[flag]++;kind|=flag;
    if(flag===1&&!onlyFirst)onlyFirst=p;
    if(flag===2&&!onlySecond)onlySecond=p;
  }
  function covered(seed,lo,hi){
    if(seed!==current)throw Error('incorrect leaf context');
    counts.seeds[kind]++;counts.words[kind]+=hi-lo;
    // All cases which fail the default first cut carry a concrete footprint.
    if(kind&2)records.push([lo,hi-lo,seed,onlyFirst,onlySecond]);
  }
  function take(){const result={counts:Object.fromEntries(Object.entries(counts).map(([k,v])=>[k,[...v]])),records:records.slice()};for(const v of Object.values(counts))v.fill(0);records.length=0;return result;}
  return {begin,prefix,covered,take};
}

export function encodeExceptions(records,lo){
  const bytes=[];let last=lo;
  function u(n){if(!Number.isSafeInteger(n)||n<0)throw Error('unsigned field');while(n>=128){bytes.push(128+(n%128));n=Math.floor(n/128);}bytes.push(n);}
  for(const [a,size,seed,first,second] of records){u(a-last);u(size);u(seed);u(first);u(second);last=a;}
  return Uint8Array.from(bytes);
}
