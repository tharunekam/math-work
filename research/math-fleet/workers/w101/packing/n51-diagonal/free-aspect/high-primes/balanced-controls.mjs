export function testFour(solve) {
  let state=29, trials=0, controls=0;
  const rand=n=>{state=(Math.imul(1103515245,state)+12345)>>>0;return (state>>>8)%n;};
  for(let iteration=0;iteration<40;iteration++){
    const n=10,seeds=[],raw=[];
    for(let k=1;k<=n;k++)seeds.push([k,k+1,1n<<BigInt(k-1)]);
    for(let i=0;i<12;i++){
      const w=2+rand(7),h=2+rand(7),m=1n<<BigInt(rand(10));seeds.push([w,h,m]);raw.push([w,h,m.toString(16)]);
    }
    const pair=[];
    for(let i=0;i<seeds.length;i++)for(let j=i+1;j<seeds.length;j++){
      const a=seeds[i],b=seeds[j];if(a[2]&b[2])continue;
      for(const [w,h] of [[a[0],a[1]],[a[1],a[0]]])for(const [p,q] of [[b[0],b[1]],[b[1],b[0]]])
        if(w===p)pair.push([w,h+q,a[2]|b[2]]);
    }
    for(let side=7;side<=14;side++){
      const target=new Set();
      for(let i=0;i<pair.length;i++)for(let j=i+1;j<pair.length;j++){
        const [w,h,x]=pair[i],[p,q,y]=pair[j];if(x&y)continue;
        if((w===side&&p===side&&h+q===side)||(w===side&&q===side&&h+p===side)||
           (h===side&&p===side&&w+q===side)||(h===side&&q===side&&w+p===side))target.add((x|y).toString(16));
      }
      const r=solve(raw,n,1,side,new Set()).positive.map(e=>e.mask);
      if(r.length!==target.size||r.some(m=>!target.has(m)))throw Error("Balanced-four differential disagreement");
      controls+=target.size;trials++;
    }
  }
  return {independentComparisons:trials,acceptedControls:controls};
}