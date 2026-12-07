export function skylineSearch(input, leftOrder, rightPatterns, nodeLimit) {
  const {width,height,labels}=input,n=labels.length;
  const bits=labels.map((_,i)=>1n<<BigInt(i));
  const dx=labels.flatMap(k=>[k,k+1]),dy=labels.flatMap(k=>[k+1,k]);
  if(!leftOrder.length||leftOrder.reduce((s,c)=>s+dy[c],0)!==height)throw Error("Invalid left side");
  const allowedOnRight=Array(2*n).fill(0n),claimedOnRight=Array(n).fill(0n);
  rightPatterns.forEach((group,j)=>{
    if(group.reduce((s,c)=>s+dy[c],0)!==height)throw Error("Invalid right side");
    const b=1n<<BigInt(j);
    for(const c of group){allowedOnRight[c]|=b;claimedOnRight[c>>1]|=b}
  });
  let allowed=(1n<<BigInt(rightPatterns.length))-1n,available=(1n<<BigInt(n))-1n;
  const placements=[],runs=[];
  function append(a,x,length) {
    if(!length)return;
    if(a.length&&a.at(-1)[0]===x)a.at(-1)[1]+=length;
    else a.push([x,length]);
  }
  let offset=0;
  for(const c of leftOrder){
    const i=c>>1;
    if(dx[c]>width||!(available&bits[i]))throw Error("Invalid initial tile");
    available&=~bits[i];
    allowed&=dx[c]===width?allowedOnRight[c]:~claimedOnRight[i];
    placements.push([labels[i],0,offset,dx[c],dy[c]]);
    append(runs,dx[c],dy[c]);offset+=dy[c];
  }
  const maxSpan=Math.max(width,height),keep=(1n<<BigInt(maxSpan+1))-1n,cache=new Map();
  function attainable(pool) {
    let current=cache.get(pool);if(current!==undefined)return current;
    current=1n;
    for(let i=0;i<n;i++)if(pool&bits[i]){
      const shifted=current<<BigInt(labels[i]);
      current=(current|shifted|(shifted<<1n))&keep;
    }
    if(cache.size<100000)cache.set(pool,current);
    return current;
  }
  let nodes=0,cutoff=false,witness=null;
  function visit(profile,pool,rights) {
    if(!rights)return false;
    if(!pool){
      if(profile.length===1&&profile[0][0]===width){witness=placements.map(a=>a.slice());return true}
      return false;
    }
    if(nodes>=nodeLimit){cutoff=true;return true}
    nodes++;
    const possible=attainable(pool);
    let first=width,target=-1,smallest=height+1,offset=0,bottom=0;
    for(let j=0;j<profile.length;j++){
      const [x,length]=profile[j];
      if(!((possible>>BigInt(width-x))&1n))return false;
      if(x<first||(x===first&&length<smallest)){first=x;smallest=length;target=j;bottom=offset}
      offset+=length;
    }
    for(const [x,h] of profile)if(x===first&&!((possible>>BigInt(h))&1n))return false;
    if(target<0)return false;
    let largest=n-1;while(largest>=0&&!(pool&bits[largest]))largest--;
    const k=labels[largest];
    let shortSpan=0,longSpan=0,fits=false;
    for(const [x,h] of profile){
      shortSpan=width-x>=k?shortSpan+h:0;
      longSpan=width-x>=k+1?longSpan+h:0;
      if(shortSpan>=k+1||longSpan>=k){fits=true;break}
    }
    if(!fits)return false;
    for(let i=n-1;i>=0;i--){
      if(!(pool&bits[i]))continue;
      for(const c of [2*i,2*i+1]){
        const end=first+dx[c],rise=dy[c];
        if(end>width||rise>smallest)continue;
        const nextRights=rights&(end===width?allowedOnRight[c]:~claimedOnRight[i]);
        if(!nextRights)continue;
        const rest=pool&~bits[i];
        if(rise<smallest&&!((attainable(rest)>>BigInt(smallest-rise))&1n))continue;
        const after=[];
        for(let t=0;t<profile.length;t++){
          if(t===target){append(after,end,rise);append(after,first,smallest-rise)}
          else append(after,profile[t][0],profile[t][1]);
        }
        placements.push([labels[i],first,bottom,dx[c],rise]);
        if(visit(after,rest,nextRights))return true;
        placements.pop();
      }
    }
    return false;
  }
  visit(runs,available,allowed);
  return {status:witness?"realized":cutoff?"deferred":"excluded",nodes,tiles:witness};
}

export function permutations(items) {
  const all=[];function place(a,rest){if(!rest.length){all.push(a.slice());return}for(let i=0;i<rest.length;i++){a.push(rest[i]);place(a,rest.slice(0,i).concat(rest.slice(i+1)));a.pop()}}
  place([],items);return all;
}
