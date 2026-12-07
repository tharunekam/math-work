function stairs(width,excessMax,phaseSeeds) {
  const mask=(1n<<BigInt(width))-1n;
  const clock=Math.ceil(21*width/10), tick=w=>((w<<2n)^((w<<1n)|w))&mask;
  let row=1n;for(let t=0;t<clock;t++)row=tick(row);
  const words=[];let a=row;do{words.push(a.toString(2).padStart(width,'0').split('').reverse().join(''));a=tick(a);if(words.length>16)throw Error('period exceeded');}while(a!==row);
  let best=0,change=[];for(let e=1;e<=excessMax;e++){let old=best;for(const q of [2*e-2,2*e-1])for(const w of words){let j=q;while(j<w.length && w[j]==='1')j++;if(j+1>=w.length)throw Error('incomplete right lookahead');best=Math.max(best,j-q+(w[j+1]==='1'?1:0));}if(best!==old)change.push({firstExcess:e,capHeightMinusExcess:best});}
  const smallWidth=512,miniMask=(1n<<512n)-1n,miniTick=v=>((v<<2n)^((v<<1n)|v))&miniMask;
  let reachable=new Set();for(const b of phaseSeeds){let v=BigInt(b^(b>>>1|b>>>2));if(!(b&3)||!(v&1n))throw Error('inadmissible input');for(let t=0;t<Math.ceil(2.1*smallWidth);t++)v=miniTick(v);reachable.add(v.toString());}
  if(reachable.size!==16 || words.length!==16)throw Error('unreached shape');
  return {width,settledBy:clock,phases:words.length,extremalChanges:change,excessMax,phaseSeeds};
}
// Construct a finite seed attaining the extremal cap at a chosen h,e.
// Only the upper bound uses the complete census. This routine verifies the lower bound directly.
function construct(h,e,tails){
 const t=h+e,D=t-1,m=2*e+29,windowMask=(1n<<BigInt(m))-1n;
 if(10*D<21*m)throw Error('outside the tested settlement range');
 let best=-1,pick;
 for(const b of tails){
  let v=BigInt(b^(b>>>1|b>>>2));
  for(let n=0;n<D;n++)v=((v<<2n)^((v<<1n)|v))&windowMask;
  for(let q=0;q<2*e;q++){
   let z=q;while(z<m && (v&(1n<<BigInt(z))))z++;
   if(z+1>=m)throw Error('right boundary');
   const R=z-q+Number((v>>BigInt(z+1))&1n);
   if(R>best){best=R;pick={b,q};}
  }
 }
 const k=e+best,r=h+2*e-1-pick.q,origin=t+k+4,width=origin+Math.max(r+18,t+k+4)+1;
 const fullMask=(1n<<BigInt(width))-1n;
 let seed=((1n<<BigInt(r+h-1))-1n)<<BigInt(origin-h);
 seed|=BigInt(pick.b)<<BigInt(origin+r-1);
 function atB(){let v=seed;for(let n=0;n<t;n++)v=((v<<1n)^(v|(v>>1n)))&fullMask;return v;}
 const at=(v,j)=>Number((v>>BigInt(origin+j))&1n);
 let initialFront=atB();
 if(!at(initialFront,e-1))throw Error('required front wave not black');
 for(let j=e-2;j>=-k;j--)if(!at(atB(),j))seed^=1n<<BigInt(origin+j-t);
 function has(v,k){for(let i=-k;i<=k-2;i++)if(!at(v,i))return false;return !!(at(v,k-1)||at(v,k));}
 let final=atB();
 if(!has(seed,h)||has(seed,h+1)||!has(final,k)||has(final,k+1))throw Error('physical witness failed');
 return {h,e,k,tail:pick.b,q:pick.q,r,initialMaskHex:seed.toString(16),origin};
}
const tails=[1,9,14,17,30,33,34,57,58,66,74,121,146,226,313,530];
const envelope=stairs(16384,8183,tails);
const witnesses=[1,2,14,15,24,25,78,79,112,113].map(e=>construct(800,e,tails));
console.log(JSON.stringify({envelope,witnesses},null,2));
