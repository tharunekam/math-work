// Geometric fixed-inventory square tiling with exact variable-size scan feasibility.
function fixedValleys(side, inventory, budget, seed=0, onlyCorner=0, tileKind="oblong") {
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
 const trail=[],memo=new Set;let visits=0,cut=false,solution=null,prune=0;
 function shuffle(t){t=Math.imul(t^(t>>>16),0x7feb352d);t=Math.imul(t^(t>>>15),0x846ca68b);return (t^(t>>>16))>>>0;}
 function visit(rem,sky){
  if(!rem){solution=[...trail];return true;}if(++visits>budget){cut=true;return false;}
  const floorMin=ks[31-Math.clz32(rem&-rem)],corner=trail.length?trail[0][0]:0,xc=[],minYs=[],ys=new Set;let x=0;
  for(let i=0;i<sky.length;i+=2){let h=sky[i+1];if(!reachable(rem,side-h))return false;xc.push(x);x+=sky[i];if(h<side)ys.add(h);}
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
 visit(all,[side,0]);return {side,ks,budget,seed,onlyCorner,visits,prune,status:solution?'witness':cut?'partial':'excluded',solution};
}
export { fixedValleys };
if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
  const [side,mask,limit,seed,corner] = process.argv.slice(2);
  const labels=[];
  for (let m=BigInt("0x"+mask),k=1;m;k++,m>>=1n) if (m&1n) labels.push(k);
  console.log(JSON.stringify(fixedValleys(Number(side),labels,Number(limit),Number(seed||0),Number(corner||0))));
}
