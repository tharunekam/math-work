'use strict';

function forbiddenMask(indices) {
  let mask=0n;
  for(const i of indices) {
    if (!Number.isInteger(i)||i<0) throw Error('invalid bit');
    mask|=1n<<BigInt(i);
  }
  return mask;
}

// Count the nonnegative integers <N whose forbidden bit positions are zero.
function maskedCount(N, mask) {
  if(N<0n||mask<0n)throw Error('negative input');
  if(N===0n)return 0n;
  let count=0n,ways=1n;
  for(let bit=1n;bit<=N;bit<<=1n) {
    if(N&bit)count=ways+((mask&bit) ? 0n : count);
    if(!(mask&bit))ways*=2n;
  }
  return count;
}
function maxArc(sorted,period,length) {
  if(length===0n)return 0;
  let best=0;
  for(const start of sorted) {
    let inside=0;
    for(const x of sorted) if((x-start+period)%period < length)inside++;
    if(inside>best)best=inside;
  }
  return best;
}
function envelope(halfWindow,rank,values,later) {
  const N=BigInt(halfWindow),P=1n<<BigInt(rank);
  if(N<0n||later.some(o=>o<rank))throw Error('range');
  const phase=values.map(BigInt),mask=forbiddenMask(later.map(o=>o-rank));
  const q=N/P,s=N%P;
  return BigInt(phase.length)*maskedCount(q,mask)
    + ((q&mask)===0n ? BigInt(maxArc(phase,P,s)) : 0n);
}
function brute() {
  // First test the parity induction against every subset of every N≤13.
  let cases=0;
  for(let n=0;n<=13;n++) {
    const m=1<<n;
    const count=new Uint8Array(m),viol=new Uint8Array(m);
    for(let x=1;x<m;x++) {
      const b=x&-x;
      const i=31-Math.clz32(b),prev=x^b;
      count[x]=count[prev]+1;
      let v=viol[prev];
      for(let j=i+1;j<n;j++)if((prev>>j)&1){const d=j-i;v|=d&-d;}
      viol[x]=v;
    }
    for(let mask=0;mask<16;mask++){
      let best=0;
      for(let x=0;x<m;x++)if(!(viol[x]&mask))best=Math.max(best,count[x]);
      if(BigInt(best)!==maskedCount(BigInt(n),BigInt(mask)))throw Error('parity optimum');
      cases++;
    }
    // Then exhaust all residues of origins, all nonempty base masks mod 4,
    // and all three later-bit masks for every subset of this entire window.
    const maxima=Array.from({length:4},()=>new Uint8Array(16*8));
    for(let origin=0;origin<4;origin++) {
      const support=new Uint8Array(m);
      for(let x=1;x<m;x++){const b=x&-x,i=31-Math.clz32(b);support[x]=support[x^b]|(1<<((origin+i)%4));}
      for(let x=0;x<m;x++) {
        const base=support[x],rest=(~base)&15;
        for(let add=rest;;add=(add-1)&rest){
          const allowed=base|add;
          if(allowed) {
            for(let w=0;w<8;w++)if(!(viol[x]&(w<<2))){
              const key=allowed*8+w;maxima[origin][key]=Math.max(maxima[origin][key],count[x]);
            }
          }
          if(!add)break;
        }
      }
    }
    for(let a=1;a<16;a++)for(let w=0;w<8;w++) {
      const phases=[0,1,2,3].filter(i=>(a>>i)&1),o=[2,3,4].filter(i=>(w>>(i-2))&1);
      const exact=Math.max(...maxima.map(arr=>arr[8*a+w]));
      if(BigInt(exact)!==envelope(BigInt(n),2,phases,o))throw Error('fiber optimum');
      cases++;
    }
  }
  return cases;
}
if(typeof module!=='undefined') {
  module.exports={envelope,maskedCount,brute};
  if(require.main===module) {
    const [receipt,window]=process.argv.slice(2);
    if(!receipt)console.log('Exhaustive subset comparisons:',brute());
    else {
      const row=JSON.parse(require('node:fs').readFileSync(receipt,'utf8'));
      const G=row.geometry;
      console.log(String(envelope(BigInt(window),row.rank,G.phases,[39,40,42,46,49,53,55,56,57])));
    }
  }
}
