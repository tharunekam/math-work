// Geometric fixed-inventory square tiling with exact variable-size scan feasibility.
// Each raw oblong contributes its even side, with a sign, to exactly one
// alternating-axis cell sum. Therefore both the sum and the difference of
// the two axis imbalances must be signed sums of the remaining even sides.
// Conversely, independent sign choices in the two projections describe an
// assignment to a signed axis for every tile (before geometric constraints).
function axisBalanceFilter(labels) {
  const weights = labels.map(k => (k + (k % 2)) / 2);
  const total = weights.reduce((s, w) => s + w, 0);
  const split = weights.length >> 1;
  const lowBits = (1 << split) - 1;

  function subsets(values, reverse) {
    const size = 2 ** values.length;
    const bits = Array(size);
    const sums = new Int32Array(size);
    bits[0] = reverse ? 1n << BigInt(total) : 1n;
    for (let mask = 1; mask < size; ++mask) {
      const bit = mask & -mask;
      const w = values[31 - Math.clz32(bit)];
      const previous = bits[mask ^ bit];
      bits[mask] = previous | (reverse ? previous >> BigInt(w) : previous << BigInt(w));
      sums[mask] = sums[mask ^ bit] + w;
    }
    return {bits, sums};
  }
  const left = subsets(weights.slice(0, split), false);
  const right = subsets(weights.slice(split), true);
  const shifts = Array.from({length: total + 1}, (_, z) => BigInt(total - z));

  return (mask, xCharge, yCharge) => {
    const lo = mask & lowBits;
    const hi = mask >>> split;
    const available = left.sums[lo] + right.sums[hi];
    function attainable(charge) {
      // Raw charges use even sides. The stored weights use half the even side.
      const twiceNegative = 2 * available - Math.abs(charge);
      if (twiceNegative < 0 || twiceNegative % 4 !== 0) return false;
      const target = twiceNegative / 4;
      return Boolean(left.bits[lo] & (right.bits[hi] >> shifts[target]));
    }
    return attainable(xCharge + yCharge) && attainable(xCharge - yCharge);
  };
}

function fixedValleys(side, inventory, budget, seed=0, onlyCorner=0, tileKind="oblong", checkAxisBalance=false) {
 if(tileKind!=="oblong"&&tileKind!=="domino")throw Error("Unknown rectangle family");
 const longSide=k=>tileKind==="domino"?2*k:k+1;
 const ks=[...inventory].sort((a,b)=>a-b),n=ks.length,all=2**n-1;
 if(n>31||ks.reduce((a,k)=>a+k*longSide(k),0)!==side*side)throw Error('bad inventory');
 const up=(1n<<BigInt(side+1))-1n,mid=n>>1,loMask=(1<<mid)-1;
 function tables(kk,rev){let d=Array(1<<kk.length);d[0]=rev?1n<<BigInt(side):1n;
  for(let m=1;m<d.length;m++){let bit=m&-m,label=kk[31-Math.clz32(bit)],k=BigInt(label),long=BigInt(longSide(label)),v=d[m^bit];
   d[m]=rev?(v|v>>k|v>>long):(v|v<<k|v<<long)&up;}return d;}
 const L=tables(ks.slice(0,mid),false),R=tables(ks.slice(mid),true),shift=Array.from({length:side+1},(_,i)=>BigInt(side-i));
 function reachable(m,z){return !!(L[m&loMask]&(R[m>>>mid]>>shift[z]));}
 const balance = tileKind==="oblong" && checkAxisBalance ? axisBalanceFilter(ks) : null;
 let colorPruned=0;
 const trail=[],memo=new Set;let visits=0,cut=false,solution=null,prune=0;
 function shuffle(t){t=Math.imul(t^(t>>>16),0x7feb352d);t=Math.imul(t^(t>>>15),0x846ca68b);return (t^(t>>>16))>>>0;}
 function visit(rem,sky){
  if(!rem){solution=[...trail];return true;}if(++visits>budget){cut=true;return false;}
  const floorMin=ks[31-Math.clz32(rem&-rem)],corner=trail.length?trail[0][0]:0,xc=[],minYs=[],ys=new Set;let x=0, xCharge=0, yCharge=0;
  for(let i=0;i<sky.length;i+=2){let h=sky[i+1];
   if(balance){const width=sky[i]; if(width%2)xCharge+=(x%2?-1:1)*(side-h); yCharge+=width*((side%2)-(h%2));}
   if(!reachable(rem,side-h))return false;xc.push(x);x+=sky[i];if(h<side)ys.add(h);}
  if(balance && !balance(rem,xCharge,yCharge)){colorPruned++;return false;}
  for(let lev of ys){let span=0;for(let i=0;i<=sky.length;i+=2){if(i<sky.length&&sky[i+1]<=lev)span+=sky[i];else if(span){if(!reachable(rem,span))return false;span=0;}}}
  const memoKey=trail.length>=3?corner+':'+rem+':'+String.fromCharCode(...sky):null;if(memoKey&&memo.has(memoKey))return false;
  let chosen=null,ci,xx,y;const edges=[];
  for(let i=0;i<sky.length;i+=2){const yy=sky[i+1],gap=sky[i],x0=xc[i>>1],cap=side-yy;if(!cap||i&&sky[i-1]<yy||i+2<sky.length&&sky[i+3]<yy)continue;
   let options=[],possible=0;
   for(let av=rem;av;av&=av-1){let b=av&-av,j=31-Math.clz32(b),k=ks[j];for(let v=0;v<2;v++){let w=v?longSide(k):k,h=v?k:longSide(k);
    if(w>gap||h>cap||!trail.length&&(v!==0||onlyCorner&&k!==onlyCorner))continue;
    if(trail.length&&k<=corner&&(x0===0||x0+w===side)&&(yy===0||yy+h===side))continue;
    if(!reachable(rem^b,gap-w)||!reachable(rem^b,cap-h))continue;
    let score=(gap===w?24:0)+(cap===h?18:0)+(i>=2&&sky[i-1]===yy+h?9:0)+(i+2<sky.length&&sky[i+3]===yy+h&&gap===w?9:0);
    options.push([b,k,w,h,score,seed?shuffle(seed+k*7919+yy*5011+x0*101+w):k]);possible|=b;}}
   if(!possible)return false;edges.push(possible);if(!chosen||options.length<chosen.length){chosen=options;ci=i;xx=x0;y=yy;}
  }
  // Distinct current valley bottom-left cells lie on distinct pieces in any completion.
  if(edges.length>=2){edges.sort((a,b)=>pop(a)-pop(b));let used=0;for(let j=0;j<edges.length;j++){used|=edges[j];if(pop(used)<=j){prune++;return false;}}}
  function pop(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
  if(!chosen)throw Error('no valley');chosen.sort((a,b)=>b[4]-a[4]||b[5]-a[5]);
  for(let [b,k,w,h] of chosen){const next=sky.slice(0,ci);function push(w,h){if(!w)return;if(next.length&&next.at(-1)===h)next[next.length-2]+=w;else next.push(w,h);}
   push(w,y+h);push(sky[ci]-w,y);for(let i=ci+2;i<sky.length;i+=2)push(sky[i],sky[i+1]);
   trail.push([k,xx,y,w,h]);if(visit(rem^b,next))return true;trail.pop();if(cut)return false;}
  if(memoKey&&memo.size<360000)memo.add(memoKey);return false;}
 visit(all,[side,0]);return {side,ks,budget,seed,onlyCorner,visits,prune,colorPruned,status:solution?'witness':cut?'partial':'excluded',solution};
}
export { fixedValleys };
if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
  const [side,mask,limit,seed,corner] = process.argv.slice(2);
  const labels=[];
  for (let m=BigInt("0x"+mask),k=1;m;k++,m>>=1n) if (m&1n) labels.push(k);
  console.log(JSON.stringify(fixedValleys(Number(side),labels,Number(limit),Number(seed||0),Number(corner||0))));
}
