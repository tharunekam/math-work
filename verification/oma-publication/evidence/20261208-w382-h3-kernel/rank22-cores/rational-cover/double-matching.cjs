"use strict";
function intervalProof(word, caps) {
  const left=Array.from({length:45},(_,i)=>Math.floor(word/2**i)%2===1);
  const open=Array(45).fill(true),adj=Array.from({length:45},()=>[]);
  for(let i=0;i<45;i++) {
    const x=45+i;
    for(let d=i+1;3*d<=x;d++){
      if(left[x-d] && left[x-2*d] && left[x-3*d]){open[i]=false;break;}
    }
  }
  for(let i=0;i<45;i++)if(open[i]){
    const x=45+i;
    for(let j=i+1;j<45;j++)if(open[j]){
      const d=j-i;
      if(x-d<45 && x-2*d>=0 && left[x-d] && left[x-2*d]){
        adj[i].push(j);adj[j].push(i);
      }
    }
  }
  const prefixes=[0];for(const o of open)prefixes.push(prefixes.at(-1)+Number(o));
  function cover(l,r){
    const mate=new Int8Array(45);mate.fill(-1);
    const seen=new Uint8Array(45);let mark=0;
    function augment(i){
      for(const y of adj[i])if(l<=y && y<r && seen[y]!==mark){
        seen[y]=mark;
        if(mate[y]===-1 || augment(mate[y])){mate[y]=i;return true;}
      }
      return false;
    }
    let size=0;
    for(let i=l;i<r;i++)if(open[i]){mark++;if(augment(i))size++;}
    return {size,edges:Array.from(mate,(x,y)=>[x,y]).filter(([x])=>x>=0)};
  }
  const cost=[0],backs=[null];
  for(let r=1;r<=45;r++){
    let best=cost[r-1]+Number(open[r-1]),how={left:r-1,right:r,kind:open[r-1]?"capacity":"forced-singleton"};
    for(let l=0;l<r;l++){
      const length=r-l,rc=cost[l],n=prefixes[r]-prefixes[l];
      if(rc+caps[length]<best){best=rc+caps[length];how={left:l,right:r,kind:"capacity"};}
      if(rc+n<best){best=rc+n;how={left:l,right:r,kind:"open-sites"};}
      if(rc+Math.floor(n/2)>=best)continue;
      const witness=cover(l,r);
      const improved=rc+n-Math.ceil(witness.size/2);
      if(improved<best){best=improved;how={left:l,right:r,kind:"double-matching",open:n,edges:witness.edges};}
    }
    cost.push(best);backs.push(how);
  }
  const parts=[];
  for(let r=45;r>0;){parts.push(backs[r]);r=backs[r].left;}
  return {bound:cost[45],parts:parts.reverse()};
}
module.exports={intervalProof};
