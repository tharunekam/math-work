function dynamicRightHalf(word, caps, options={}) {
  const n=90,start=45;
  const yes=new Uint8Array(n);
  for(let i=0;i<start;i++)yes[i]=Math.floor(word/2**i)%2;
  let banned=new Uint8Array(n);
  for(let i=start;i<n;i++)for(let d=1;3*d<=i;d++)if(yes[i-d]&&yes[i-2*d]&&yes[i-3*d]){banned[i]=1;break;}
  const update=options.update??Array.from({length:n},(_,x)=>{
    const rules=[];
    for(let y=Math.max(start,x+1);y<n;y++)for(let d=1;3*d<=y;d++){
      const positions=[y-d,y-2*d,y-3*d],index=positions.indexOf(x);
      if(index>=0){positions.splice(index,1);rules.push([y,...positions]);}
    }
    return rules;
  });
  function bounds(from,banned){
    const upper=new Uint8Array(n+1);
    for(let i=n-1;i>=from;i--){
      upper[i]=upper[i+1]+(banned[i]?0:1);
      if(!banned[i])for(const len of [4,7,12,14,16,18,20,22,24,26,29]){
        if(i+len>n)break;
        upper[i]=Math.min(upper[i],caps[len]+upper[i+len]);
      }
    }
    return upper;
  }
  let nodes=0,branches=0,rootBound;
  function visit(i,k,forbidden,upper){
    nodes++;
    if(k===0)return true;
    while(i<n&&forbidden[i])i++;
    if(upper[i]<k)return false;
    branches++;
    if(visit(i+1,k,forbidden,upper))return true;
    yes[i]=1;
    const child=forbidden.slice();
    let changed=false;
    for(const [j,a,b] of update[i])if(!child[j]&&yes[a]&&yes[b]){child[j]=1;changed=true;}
    const outcome=visit(i+1,k-1,child,changed?bounds(i+1,child):upper);
    yes[i]=0;
    return outcome;
  }
  const upper=bounds(45,banned);
  rootBound=upper[45];const feasible=visit(45,18,banned,upper);
  return {word,feasible,nodes,branches,rootBound};
}

module.exports = { dynamicRightHalf };
