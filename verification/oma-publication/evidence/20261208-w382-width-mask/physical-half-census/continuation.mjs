export function fixedSuffixBoards(rank,suffixRank,suffixes) {
  const n=22,lim=1<<n,k=rank-suffixRank;
  const prefix=[];
  const population=new Uint8Array(lim);
  for(let w=1;w<lim;w++){
    population[w]=population[w&(w-1)]+1;
    if(population[w]!==k)continue;
    let d=1;
    for(;d<=7;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))break;
    if(d===8)prefix.push(w);
  }
  const out={};
  for(const suffix of suffixes){
    const edges=[];
    let forcedOff=0;
    for(let d=1;d<=14;d++)for(let a=0;a+3*d<45;a++){
      if(a>=n||a+3*d<n)continue;
      let left=0,right=0;
      for(let j=a;j<=a+3*d;j+=d){if(j<n)left|=1<<j;else right|=1<<(j-n)}
      if((right&suffix)!==right)continue;
      if((left&(left-1))===0)forcedOff|=left;
      else edges.push(left);
    }
    const minimal=[...new Set(edges)].filter(e=>(e&forcedOff)===0);
    out[suffix]=[];
    for(const w of prefix){
      if((w&forcedOff)||minimal.some(e=>(w&e)===e))continue;
      out[suffix].push(w+suffix*2**n);
    }
  }
  return out;
}

export function suffixesOfRank(rank) {
  const out=[];
  const pop=new Uint8Array(1<<23);
  for(let w=1;w<pop.length;w++){
    pop[w]=pop[w&(w-1)]+1;
    if(pop[w]!==rank)continue;
    let d=1;for(;d<=7;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))break;
    if(d===8)out.push(w);
  }
  return out;
}

export function progressionConstraints(){
  const cross=[],pureRight=[],pureLeft=[];
  for(let d=1;d<=29;d++)for(let a=0;a+3*d<90;a++){
    let left=0n,right=0n;
    for(let i=a;i<=a+3*d;i+=d){
      if(i<45)left|=1n<<BigInt(i);
      else right|=1n<<BigInt(i-45);
    }
    if(left===0n)pureRight.push(right);
    else if(right===0n)pureLeft.push(left);
    else cross.push([left,right]);
  }
  return board=>{
    const fixed=BigInt(board),rows=new Set(pureRight);
    for(const e of pureLeft)if((e&fixed)===e)throw Error("Fixed sites contain a progression");
    for(const [left,right] of cross)if((left&fixed)===left)rows.add(right);
    return [...rows];
  };
}

export function capacityOracles(){
  const cap=new Uint8Array(1<<23),pop=new Uint8Array(1<<23),evenByte=new Uint8Array(256),oddByte=new Uint8Array(256);
  for(let v=0;v<256;v++)for(let j=0;j<4;j++){evenByte[v]|=((v>>(2*j))&1)<<j;oddByte[v]|=((v>>(2*j+1))&1)<<j}
  for(let w=1;w<cap.length;w++){
    pop[w]=1+pop[w&(w-1)];let found=0,d=1;
    for(;d<=7;d++){found=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(found)break}
    if(!found){cap[w]=pop[w];continue}
    const bit=found&-found;
    cap[w]=Math.max(cap[w^bit],cap[w^(bit<<d)],cap[w^(bit<<(2*d))],cap[w^(bit<<(3*d))]);
  }
  function parityMasks(lo,hi) {
    let even=0,odd=0;
    for(let i=0;i<6;i++){const b=i<4?(lo>>>(8*i))&255:(hi>>>(8*(i-4)))&255;even|=evenByte[b]<<(4*i);odd|=oddByte[b]<<(4*i)}
    return [even,odd];
  }
  function upper(mask) {
    const lo=Number(mask&0xffffffffn),hi=Number(mask>>32n);
    const c0=cap[lo&0x7fffff]+cap[(lo>>>23)|(hi<<9)];
    const c1=cap[lo&0x3fffff]+cap[(lo>>>22)|(hi<<10)];
    const [ev,od]=parityMasks(lo,hi);
    return Math.min(c0,c1,cap[ev]+cap[od]);
  }
  return {cap,pop,upper};
}

export function hittingBudget(board,k,induce,upper) {
  const edges=induce(board);
  const full=(1n<<45n)-1n;
  let singleton=0n;
  for(const e of edges)if((e&(e-1n))===0n)singleton|=e;
  const cardinal=x=>{let n=0;while(x){x&=x-1n;n++}return n};
  const groups=[[],[],[],[],[]];
  for(const e of edges)if((e&singleton)===0n)groups[cardinal(e)].push(e);
  const minimal=[],seen=new Set();
  for(const group of groups)for(const e of group){
    let sub=(e-1n)&e;
    while(sub!==0n&&!seen.has(sub))sub=(sub-1n)&e;
    if(sub===0n){minimal.push(e);seen.add(e)}
  }
  let calls=0,lbCuts=0,capCuts=0;
  function feasible(rows,budget,availableMask) {
    calls++;
    if(budget<0)return false;
    if(upper(availableMask)<k){capCuts++;return false}
    if(!rows.length)return true;
    let used=0n,packing=0;
    for(const e of rows)if((used&e)===0n){used|=e;if(++packing>budget){lbCuts++;return false}}
    let branch=rows[0];
    while(branch){const v=branch&-branch;branch^=v;if(feasible(rows.filter(e=>(e&v)===0n),budget-1,availableMask^v))return true}
    return false;
  }
  const available=45-cardinal(singleton),pass=!feasible(minimal,available-k,full^singleton);
  return {board,k,pass,available,minimalEdges:minimal.length,nodes:calls,lowerBoundCuts:lbCuts,capacityCuts:capCuts};
}

export function proveOppositeBounds(sets,rank,solve,induce,upper){
  const perSuffix={};let calls=0,capacityCuts=0,packingCuts=0,maxNodes=0,covered=0,hardest=null;
  for(const [suffix,boards] of Object.entries(sets)){
    let localCalls=0,localLargest=0;
    for(const board of boards){
      const r=solve(board,41-rank,induce,upper);
      if(!r.pass)throw Error("41-point candidate in rank-"+rank+" on "+board);
      localCalls+=r.nodes;localLargest=Math.max(localLargest,r.nodes);
      capacityCuts+=r.capacityCuts;packingCuts+=r.lowerBoundCuts;
      if(r.nodes>maxNodes){maxNodes=r.nodes;hardest=board}covered++;
    }
    perSuffix[suffix]={covered:boards.length,nodes:localCalls,maximumNodes:localLargest}; calls+=localCalls;
  }
  return {rank,targetOpposite:41-rank,boards:covered,searchNodes:calls,packingCuts,capacityCuts,maximumNodes:maxNodes,hardest,perSuffix};
}
