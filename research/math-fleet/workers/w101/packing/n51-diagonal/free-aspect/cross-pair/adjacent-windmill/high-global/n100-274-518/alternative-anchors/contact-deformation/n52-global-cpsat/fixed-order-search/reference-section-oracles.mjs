/** Independent finite cell and interval controls for skyline section pruning. */

export function crossSectionReview(controls) {
  function marginMap(labels) {
    const sorted=[...labels].sort((a,b)=>a-b), map=new Map(sorted.map(k=>[k,0]));
    let cost=0;
    for(let count=1;count<sorted.length;count++) {
      cost+=sorted[count-1]+1;
      if(cost<sorted[count]) for (let j=0;j<count;j++) map.set(sorted[j],sorted[count]);
    }
    return map;
  }
  function test(heights,side,remaining,margins) {
    const cache=new Map();
    function possible(n,q) {
      if(!cache.has(q)) {
        const eligible=remaining.filter(k=>margins.get(k)<=q);
        let mask=1n;const cap=(1n<<BigInt(side+1))-1n;
        for(const label of eligible) mask=(mask|(mask<<BigInt(label))|(mask<<BigInt(label+1)))&cap;
        cache.set(q,mask);
      }
      return Boolean((cache.get(q)>>BigInt(n))&1n);
    }
    function runs(y) {
      let intervals=[],start=-1;
      for(let x=0;x<=side;x++){
        if(x<side&&heights[x]<=y) {if(start<0)start=x;}
        else if(start>=0){intervals.push([start,x]);start=-1;}
      }
      return intervals;
    }
    const vertical=heights.every((h,x)=>possible(side-h,Math.min(x,side-1-x)));

    let all=true,bands=true;
    for(let y=0;y<side;y++){
      const q=Math.min(y,side-1-y);
      if(runs(y).some(([a,b])=>!possible(b-a,q))){all=false;break;}
    }
    const levels=[...new Set([0,...heights,side])].sort((a,b)=>a-b);
    for(let i=0;i+1<levels.length;i++){
      const lo=levels[i],hi=levels[i+1],q=Math.min(lo,side-hi);
      if(runs(lo).some(([a,b])=>!possible(b-a,q))){bands=false;break;}
    }
    return{all,bands,vertical};
  }
  let exact=0,solutions=0,random=0,randomHorizontalPass=0,randomVerticalPass=0,seed=598731;
  function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  const sourceCounts=[];
  for(const control of controls){
    if(control.status!=="packing")continue;
    const side=control.replay.side,tiles=control.tiles,labels=tiles.map(t=>t[0]),margins=marginMap(labels);
    const heights=new Array(side).fill(0);
    const placed=new Set();
    for(let i=0;i<=tiles.length;i++){
      const remaining=labels.filter(k=>!placed.has(k));
      const result=test(heights,side,remaining,margins);
      if(!result.all||!result.bands||!result.vertical)throw Error("False exclusion at known original prefix "+i);
      exact++; solutions++;
      if(i===tiles.length)break;
      const [k,x,y,w,h]=tiles[i];if(placed.has(k))throw Error("Duplicate label");
      for(let j=x;j<x+w;j++){if(heights[j]!==y)throw Error("Input not an exact bottom-up skyline");heights[j]=y+h;}
      placed.add(k);
    }
    sourceCounts.push(tiles.length+1);
  }
  for(let iteration=0;iteration<3000;iteration++){
    const side=5+rand()%22;
    const labels=Array.from({length:1+rand()%12},(_,i)=>i+1).filter(()=>rand()%5!==0);
    const margins=marginMap(labels), remaining=labels.filter(()=>rand()%4!==0);
    const heights=Array.from({length:side},()=>rand()%(side+1));
    const result=test(heights,side,remaining,margins);
    if(result.all!==result.bands)throw Error("Band result differs from every-row oracle");
    exact++;random++;randomHorizontalPass+=Number(result.all);randomVerticalPass+=Number(result.vertical);
  }
  return{cases:exact,positiveTilingPrefixes:solutions,randomProfiles:random,randomHorizontalPass,randomVerticalPass,allResultsAgree:true,positivePrefixCounts:sourceCounts};
}

export function independentClippingAndComponents(controls) {
  function margins(labels) {
    const sorted=labels.slice().sort((a,b)=>a-b), out=Object.fromEntries(sorted.map(k=>[k,0]));
    let total=0;
    for(let i=0;i+1<sorted.length;i++) {
      total+=sorted[i]+1;
      if(total<sorted[i+1])for(const k of sorted.slice(0,i+1))out[k]=sorted[i+1];
    }
    return out;
  }
  function componentColumns(profile,side){
    const out=[];let area=0,start=0;
    for(let x=0;x<=side;x++){
      if(x<side&&profile[x]<side){if(!area)start=x;area+=side-profile[x];}
      else if(area){out.push({start,end:x,area});area=0;}
    }
    return out;
  }
  function floodAreas(profile,side){
    const seen=new Uint8Array(side*side),out=[];
    for(let y=0;y<side;y++)for(let x=0;x<side;x++){
      const i=y*side+x;
      if(seen[i]||y<profile[x])continue;
      const stack=[i];seen[i]=1;let area=0;
      while(stack.length){
        const at=stack.pop(),cx=at%side,cy=Math.floor(at/side);area++;
        for(const [u,v] of [[cx-1,cy],[cx+1,cy],[cx,cy-1],[cx,cy+1]]){
          const j=v*side+u;
          if(u<0||v<0||u>=side||v>=side||v<profile[u]||seen[j])continue;
          seen[j]=1;stack.push(j);
        }
      }
      out.push(area);
    }
    return out.sort((a,b)=>a-b);
  }
  function possibleSegment(side,low,high,perpendicular,labels,margin){
    const length=high-low;
    const reachable=Array(length+1).fill(false);reachable[0]=true;
    for(const k of labels){
      const m=margin[k];
      const options=[];
      for(const d of [k,k+1]){
        let fits=false;
        if(perpendicular>=m&&perpendicular<side-m){
          for(let x=low;x+d<=high;x++)if(x>=m&&x+d<=side-m){fits=true;break;}
        }
        if(fits)options.push(d);
      }
      const previous=reachable.slice();
      for(let n=0;n<=length;n++)if(previous[n])for(const d of options)if(n+d<=length)reachable[n+d]=true;
    }
    return reachable[length];
  }
  function clippedBitset(side,low,high,perpendicular,labels,margin){
    let reachable=1n;const cap=(1n<<BigInt(high-low+1))-1n;
    const q=Math.min(perpendicular,side-1-perpendicular);
    for(const k of labels){
      const m=margin[k];if(m>q)continue;
      const capacity=Math.min(high,side-m)-Math.max(low,m),before=reachable;
      if(k<=capacity)reachable|=before<<BigInt(k);
      if(k+1<=capacity)reachable|=before<<BigInt(k+1);
      reachable&=cap;
    }
    return Boolean((reachable>>BigInt(high-low))&1n);
  }
  let prefixCount=0, splitPrefixes=0, prefixComponents=0;
  for(const row of controls.filter(x=>x.status==="packing")){
    const S=row.replay.side, heights=Array(S).fill(0), tiles=row.tiles;
    for(let p=0;p<=tiles.length;p++){
      const spans=componentColumns(heights,S), flood=floodAreas(heights,S), sizes=spans.map(s=>s.area).sort((a,b)=>a-b);
      if(JSON.stringify(sizes)!==JSON.stringify(flood))throw Error("Component mismatch in full positive board");
      for(const span of spans){
        const assigned=tiles.slice(p).filter(t=>t[1]>=span.start&&t[1]+t[3]<=span.end);
        if(assigned.reduce((s,t)=>s+t[3]*t[4],0)!==span.area)throw Error("Actual areas disagree");
      }
      prefixCount++;prefixComponents+=spans.length;if(spans.length>1)splitPrefixes++;
      if(p<tiles.length){const [k,x,y,w,h]=tiles[p];for(let j=x;j<x+w;j++){if(heights[j]!==y)throw Error("Non-skyline positive");heights[j]=y+h;}}
    }
  }
  let seed=12930477;const rand=()=> (seed=(Math.imul(seed,1664525)+1013904223)>>>0);
  let randomComponents=0,randomMulti=0,clippedTests=0,clippedPass=0;
  for(let i=0;i<2500;i++){
    const side=5+(rand()>>>8)%16,profile=Array.from({length:side},()=>((rand()>>>8)%5===0?side:(rand()>>>8)%side));
    const actual=componentColumns(profile,side).map(s=>s.area).sort((x,y)=>x-y),expected=floodAreas(profile,side);
    if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("Random component mismatch");
    randomComponents+=actual.length;if(actual.length>1)randomMulti++;
    const labels=Array.from({length:10},(_,i)=>i+1).filter(()=>((rand()>>>12)%3)!==0);
    const m=margins(labels);const remaining=labels.filter(()=>((rand()>>>8)%5)!==0);
    for(let j=0;j<4;j++){
      const low=(rand()>>>8)%side,high=low+1+(rand()>>>12)%(side-low),q=(rand()>>>8)%side;
      const a=possibleSegment(side,low,high,q,remaining,m),b=clippedBitset(side,low,high,q,remaining,m);
      if(a!==b)throw Error("Independent interval placement oracle mismatch");
      clippedTests++;if(b)clippedPass++;
    }
  }
  return{positivePrefixes:prefixCount,positivePrefixComponents:prefixComponents,positiveMultiComponentPrefixes:splitPrefixes,randomProfiles:2500,randomComponents,randomMultiComponentProfiles:randomMulti,clippedOrientationTests:clippedTests,clippedReachable:clippedPass,allAgreed:true};
}
