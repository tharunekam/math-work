export function packSquare(side,labels,{budget=100000,prefix=[],controlFirst=0,order=0}={}) {
  if(labels.length>30||!labels.length||labels.some((v,i)=>!Number.isInteger(v)||v<1||(i&&v<=labels[i-1])))throw Error("Use at most thirty indexed pieces");
  if(labels.reduce((sum,k)=>sum+k*(k+1),0)!==side*side)throw Error("Wrong inventory area");
  const full=2**labels.length-1, ceiling=(1n<<BigInt(side+1))-1n;
  const cuts={line:0,corner:0,capacity:0},path=[],steps=[],sumsCache=new Map();
  let nodes=0,deepest=[],found=null,stopped=false,next=null,first=0;
  const which=b=>31-Math.clz32(b);
  const has=(bits,n)=>Boolean((bits>>BigInt(n))&1n);
  function sums(mask) {
    const cached=sumsCache.get(mask);if(cached!==undefined)return cached;
    let reach=1n;
    for(let bits=mask;bits;bits&=bits-1){const k=labels[which(bits&-bits)];
      const shifted=reach<<BigInt(k);reach=(reach|shifted|(shifted<<1n))&ceiling;
    }
    if(sumsCache.size>210000)sumsCache.clear();sumsCache.set(mask,reach);return reach;
  }
  function lineOk(sky,reach) {
    const levels=new Set();
    for(const [, ,h] of sky){if(!has(reach,side-h))return false;levels.add(h)}
    for(const y of levels) {
      if(y===side)continue;
      let span=0;
      for(const [l,r,h] of sky){
        if(h<=y)span+=r-l;
        else if(span){if(!has(reach,span))return false;span=0}
      }
      if(span&&!has(reach,span))return false;
    }
    return true;
  }
  function available(sky,mask) {
    // Every tile of side at least k must occupy cells belonging to a vacant
    // axis-aligned rectangle capable of containing a k by k+1 box.
    let cumulative=0;
    for(let i=labels.length-1;i>=0;i--)if(mask&(1<<i)){
      const k=labels[i];cumulative+=k*(k+1);
      if(i%4!==0&&i!==labels.length-1)continue;
      let capacity=0;
      for(let j=0;j<sky.length;j++) {
        let best=0,h=0;
        for(let l=j;l>=0;l--){
          h=Math.max(h,sky[l][2]);let top=h;
          for(let r=j;r<sky.length;r++){
            top=Math.max(top,sky[r][2]);const w=sky[r][1]-sky[l][0],v=side-top;
            if(w>=k&&v>=k&&(w>k||v>k))best=Math.max(best,v);
          }
        }
        capacity+=best*(sky[j][1]-sky[j][0]);
      }
      if(capacity<cumulative)return false;
    }
    return true;
  }
  function place(sky,j,w,h) {
    const [l,r,y]=sky[j],split=[[l,l+w,y+h]];if(l+w<r)split.push([l+w,r,y]);
    const work=[...sky.slice(0,j),...split,...sky.slice(j+1)],result=[];
    for(const [a,b,z] of work){const p=result[result.length-1];if(p&&p[2]===z)p[1]=b;else result.push([a,b,z])}
    return result;
  }
  function dfs(sky,mask,resuming) {
    if(nodes>=budget&&!resuming){next=steps.slice();stopped=true;return}
    nodes++;if(path.length>deepest.length)deepest=path.slice();
    if(!mask){if(sky.length!==1||sky[0][2]!==side)throw Error("Incomplete geometry");found=path.slice();return}
    const reach=sums(mask);
    if(!lineOk(sky,reach)){cuts.line++;return}
    if(!available(sky,mask)){cuts.capacity++;return}
    let candidates=null;
    for(let j=0;j<sky.length;j++){
      const [x,end,y]=sky[j];if(y===side||(j&&sky[j-1][2]<y)||(j+1<sky.length&&sky[j+1][2]<y))continue;
      const moves=[];
      for(let rest=mask;rest;rest&=rest-1){
        const bit=rest&-rest,i=which(bit),k=labels[i];
        if(!path.length&&controlFirst&&k!==controlFirst)continue;
        for(let rot=0;rot<2;rot++){
          if(!path.length&&rot===0)continue;
          const w=k+rot,h=k+1-rot;
          if(x+w>end||y+h>side)continue;
          if(path.length&&k>first&&(x===0||x+w===side)&&(y===0||y+h===side))continue;
          const bits=sums(mask^bit);
          if(!has(bits,end-x-w)||!has(bits,side-y-h))continue;
          const align=Number(x+w===end)*8+Number(y+h===side)*7+Number(j>0&&sky[j-1][2]===y+h)*4+Number(j+1<sky.length&&x+w===end&&sky[j+1][2]===y+h)*4;
          moves.push([j,bit,k,w,h,align]);
        }
      }
      if(!moves.length){cuts.corner++;return}
      if(!candidates||candidates.length>moves.length)candidates=moves;
    }
    if(!candidates)throw Error("No valley");candidates.sort((a,b)=>b[5]-a[5]||(order? a[2]-b[2]:b[2]-a[2])||a[3]-b[3]);
    const d=steps.length,start=resuming&&d<prefix.length?prefix[d]:0;
    if(start>=candidates.length)throw Error("Checkpoint does not replay");
    for(let z=start;z<candidates.length;z++){
      const [j,bit,k,w,h]=candidates[z],[x,,y]=sky[j];if(!d)first=k;
      path.push([k,x,y,w,h]);steps.push(z);dfs(place(sky,j,w,h),mask^bit,resuming&&d<prefix.length&&z===start);
      if(found||stopped)return;path.pop();steps.pop();
    }
  }
  dfs([[0,side,0]],full,true);
  return {side,labels,nodes,cuts,status:found?"found":stopped?"budget":"exhausted",next,deepest,found};
}
