// Precompute catalogue memberships once for many prefixes of the same
// forbidden-label anchor. Four unsigned words cover all labels up to 126.
export function prepareHighCovers(values,maximum=126) {
  const masks=values.slice().sort((a,b)=>a<b?-1:a>b?1:0),member=new Set(masks),ranked=Array.from({length:maximum},()=>[]);
  const bits=Array.from({length:4},()=>new Uint32Array(masks.length)),end=new Uint32Array(maximum+1);
  let high=0;
  for(let i=0;i<masks.length;i++){
    const m=masks[i],n=m.toString(2).length;
    while(high<n)end[high++]=i;
    for(let w=0;w<4;w++){let word=Number(m>>BigInt(32*w)&4294967295n);
      bits[w][i]=word;
      while(word){const b=word&-word;ranked[32*w+31-Math.clz32(b)].push(i);word=(word^b)>>>0;}
    }
  }
  while(high<=maximum)end[high++]=masks.length;
  return (target,n,budget=2500000)=>{
    const bound=end[n],where=[];
    for(let j=0;j<n;j++)if(target&1n<<BigInt(j)){
      const list=ranked[j];let a=0,b=list.length;
      while(a<b){const m=(a+b)>>>1;if(list[m]<bound)a=m+1;else b=m;}
      where.push({j,list,size:a});
    }
    where.sort((a,b)=>a.size-b.size);
    const trail=[],dead=new Set();
    let nodes=0,checks=0,limited=false;
    function visit(m){
      nodes++;if(checks>budget){limited=true;return false;}
      if(!m)return true;
      if(member.has(m)){trail.push(m);return true;}
      if(dead.has(m))return false;
      const deny=[0,32,64,96].map(k=>~Number(m>>BigInt(k)&4294967295n));
      let best=null;
      for(const {j,list,size} of where){
        if(!(m&1n<<BigInt(j)))continue;
        const choices=[];
        for(let k=0;k<size;k++){checks++;const i=list[k];
          if((bits[0][i]&deny[0])||(bits[1][i]&deny[1])||(bits[2][i]&deny[2])||(bits[3][i]&deny[3]))continue;
          choices.push(i);if(best&&choices.length>=best.length)break;
        }
        if(!choices.length){dead.add(m);return false;}
        if(!best||choices.length<best.length)best=choices;
        if(best.length===1)break;
      }
      for(const i of best){const v=masks[i];trail.push(v);if(visit(m^v))return true;trail.pop();if(limited)return false;}
      dead.add(m);return false;
    }
    const ok=visit(target);
    if(ok&&trail.reduce((m,v)=>{if(m&v)throw Error("overlap");return m|v;},0n)!==target)throw Error("gap");
    return {status:ok?"witness":limited?"partial":"excluded",chosen:ok?trail.map(m=>m.toString(16)):[],nodes,checks};
  };
}
