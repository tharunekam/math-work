// Enumerate balanced four-leaf slicing trees for consequential square sides.
// Within a side, materialize two-leaf recipes for one pair of complementary
// strip heights at a time. Both horizontal and vertical inner cuts are allowed.
export function balancedFourSquares(raw,n,minimumLabel,side,known,tileKind="oblong") {
  if(tileKind!=="oblong"&&tileKind!=="domino")throw Error("Unsupported tile family");
  const longer=k=>tileKind==="domino"?2*k:k+1;

  const key=(w,h)=>Math.min(w,h)+"/"+Math.max(w,h), limit=1n<<BigInt(n), highLimit=1n<<BigInt(minimumLabel-1);
  const shapes=new Map(),seenLeaf=new Set(),found=new Map();
  function add(w,h,m){
    if(m<=0n||m>=limit||Math.max(w,h)>side)return;
    const type=key(w,h),id=type+"/"+m;
    if(seenLeaf.has(id))return;seenLeaf.add(id);
    if(!shapes.has(type))shapes.set(type,[]);shapes.get(type).push(m);
  }
  for(let k=1;k<=n;k++)add(k,longer(k),1n<<BigInt(k-1));
  for(const [w,h,m] of raw)add(w,h,BigInt("0x"+m));
  let leafPairs=0,stripPairs=0,unknownPlacements=0;
  function strips(height){
    const seen=new Map();
    function cut(w1,h1,w2,h2,x2,y2){
      const a=shapes.get(key(w1,h1)),b=shapes.get(key(w2,h2));if(!a||!b)return;
      for(let i=0;i<a.length;i++)for(let j=a===b?i+1:0;j<b.length;j++){
        leafPairs++;const x=a[i],y=b[j];if(x&y)continue;
        const m=x|y;if(seen.has(m))continue;
        seen.set(m,{m,x,y,w1,h1,w2,h2,x2,y2});
      }
    }
    for(let c=1;c<=side-c;c++)cut(c,height,side-c,height,c,0);
    for(let c=1;c<=height-c;c++)cut(side,c,side,height-c,0,c);
    return [...seen.values()];
  }
  function record(z,offset){return [[z.x.toString(16),0,offset,z.w1,z.h1],[z.y.toString(16),z.x2,offset+z.y2,z.w2,z.h2]];}
  for(let lo=1;lo<=side-lo;lo++){
    const a=strips(lo);if(!a.length)continue;
    const b=lo===side-lo?a:strips(side-lo);
    for(let i=0;i<a.length;i++)for(let j=a===b?i+1:0;j<b.length;j++){
      stripPairs++;const x=a[i],y=b[j];if(x.m&y.m)continue;
      const m=x.m|y.m;if(m<highLimit||known.has(m))continue;
      unknownPlacements++;
      if(!found.has(m))found.set(m,{mask:m.toString(16),side,leaves:record(x,0).concat(record(y,lo))});
    }
  }
  return {side,leafPairs,stripPairs,unknownPlacements,positive:[...found.values()]};
}