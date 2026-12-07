'use strict';

// Enumerate the coordinatewise minimal suffix vectors of a fixed B3 prefix.
// The search is over all larger integers, with no imposed coordinate cutoff.
function suffixBasis(prefix, length, engine) {
  if (!Number.isSafeInteger(length) || length < 1 || length > 12 ||
      !Array.isArray(prefix) || !prefix.length ||
      prefix.some((x,i) => !Number.isSafeInteger(x) || x < 0 || i && x <= prefix[i-1])) {
    throw Error('expected a nonempty increasing natural prefix and a positive suffix length at most twelve');
  }
  const triples = new Set();
  for (let i=0;i<prefix.length;i++) for(let j=i;j<prefix.length;j++) {
    for(let k=j;k<prefix.length;k++) {
      const sum=prefix[i]+prefix[j]+prefix[k];
      if(!Number.isSafeInteger(sum)||triples.has(sum))throw Error('prefix failed direct triple verification');
      triples.add(sum);
    }
  }
  let basis=[], greatestTest=0;
  const visits=Array(length+1).fill(0);
  const last=xs=>xs[xs.length-1];
  const dominates=(a,b)=>a.every((x,i)=>x<=b[i]);
  function retain(candidate) {
    if(basis.some(a=>dominates(a,candidate))) return;
    basis=basis.filter(a=>!dominates(candidate,a));
    basis.push(candidate.slice());
  }
  function least(ledger,M) {
    // 3M+1 always works because the sums with 0,1,2,3 new sites are separated.
    const limit=3*M+1;
    if(!Number.isSafeInteger(limit))throw RangeError('safe integer limit exceeded');
    let hi=Math.min(limit,M+1024);
    let first;
    for(;;) {
      engine.candidates(ledger,M+1,hi,x=>{if(first===undefined)first=x;});
      if(first!==undefined) return first;
      if(hi===limit)throw Error('separated append was rejected');
      hi=Math.min(limit,M+2*(hi-M));
    }
  }
  function diagonalBound(suffix) {
    let bound=Infinity;
    for(const a of basis)if(suffix.every((x,i)=>a[i]<=x))bound=Math.min(bound,last(a));
    return bound;
  }
  function visit(ledger,M,suffix) {
    const j=suffix.length;visits[j]++;
    if(j===length){retain(suffix);return;}
    if(j>0 && basis.some(a=>suffix.every((y,i)=>a[i]<=y) &&
        a.slice(j).every((y,i)=>y<=M+i+1))) return;
    // An actual completion with this prefix supplies a finite bounding orthant.
    let greedy=suffix.slice(),gLedger=ledger,gM=M;
    while(greedy.length<length) {
      const x=least(gLedger,gM);greedy.push(x);
      if(greedy.length<length){gLedger=engine.addValue(gLedger,x,gM);gM=x;}
    }
    retain(greedy);
    if(j===length-1) return;  // least last coordinate dominates every other choice here.
    const bound=diagonalBound(suffix);
    if(!Number.isFinite(bound))throw Error('missing finite bounding completion');
    greatestTest=Math.max(greatestTest,bound-1);
    engine.candidates(ledger,M+1,bound-1,x=>{
      // Each unselected coordinate is at least x+(its index−j).
      if(basis.some(a=>suffix.every((y,i)=>a[i]<=y) &&
          a.slice(j).every((y,i)=>y<=x+i))) return;
      visit(engine.addValue(ledger,x,M),x,[...suffix,x]);
    });
  }
  visit(engine.signedState(prefix),last(prefix),[]);
  basis.sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
  return {prefix,length,basis,visits,greatestTest};
}
if(typeof module!=='undefined')module.exports={suffixBasis};
