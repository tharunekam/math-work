"use strict";
function naturalEdges(k){
  const edges=[];
  for(let tier=1;tier<=k;tier++)for(let i=0;i<tier;i++)edges.push({tier,a:i,b:k+tier-1-i});
  return edges;
}
function splitTest(n,ranks) {
  const k=ranks.length,need=naturalEdges(k),edges=[];
  for(let h=0;h<k;h++){let r=ranks[h];for(let i=0;i<r;i++)edges.push([h+1,i,i+n-r]);}
  const owner=Array(n).fill(-1),used=Array(edges.length).fill(false),assignment=[];
  function rec(i) {
    if(i===need.length)return true;
    const e=need[i];
    for(let h=0;h<edges.length;h++){
      const [tier,x,y]=edges[h];if(used[h]||tier>e.tier)continue;
      for(const [u,v]of [[x,y],[y,x]]) {
        if((owner[u]!==-1&&owner[u]!==e.a)||(owner[v]!==-1&&owner[v]!==e.b))continue;
        const ou=owner[u],ov=owner[v];owner[u]=e.a;owner[v]=e.b;used[h]=true;assignment.push([h,u,v]);
        if(rec(i+1))return true;assignment.pop();used[h]=false;owner[u]=ou;owner[v]=ov;
      }
    }
    return false;
  }
  return rec(0);
}function markCounts(n,ranks,maxMarks=2*ranks.length) {
  const K=ranks.length,edges=[];
  for(let t=0;t<K;t++)for(let i=0;i<ranks[t];i++) {
    const j=i+n-ranks[t]; edges.push([i,j,t],[j,i,t]);
  }
  const radix=maxMarks+1,places=Array.from({length:K},(_,i)=>radix**i),counts=new Map();
  const R=new Uint8Array(n),C=new Uint8Array(n),V=new Uint8Array(n);
  function visit(start,count,j,mon) {
    const code=mon*(2*maxMarks+1)+j;
    counts.set(code,(counts.get(code)||0)+1);
    if(count===maxMarks)return;
    for(let h=start;h<edges.length;h++){
      const [a,b,rank]=edges[h];if(R[a]||C[b])continue;
      R[a]=1;C[b]=1;const dis=(V[a]===0)+(V[b]===0);V[a]++;V[b]++;
      for(let t=rank;t<K;t++)visit(h+1,count+1,j+dis,mon+places[t]);
      R[a]=0;C[b]=0;V[a]--;V[b]--;
    }
  }
  visit(0,0,0,0);return counts;
}
function compareTails(A,B,n,k){
  const maxMarks=2*k,stride=2*maxMarks+1,radix=maxMarks+1,mono=radix**k;
  for(let m=0;m<mono;m++) {
    let a=0,b=0;for(let j=stride-1;j>=0;j--){
      a+=A.get(m*stride+j)||0;b+=B.get(m*stride+j)||0;
      if(b<a)return {m,j,natural:a,actual:b};
    }
  }
  return null;
}
function abundant(n,r) {
  return r>20 || (r>10 && 2*(n-r)>=n);
}
function verifyOrder(n) {
  const sparse=[];
  for(let r=1;r<n;r++)if(!abundant(n,r))sparse.push(r);
  const base=markCounts(n,[1,2,3]);
  let split=0,explicit=0;const exceptions=[];
  for(let a of sparse)for(let b of sparse) {
    if(a===b)continue;
    if(!splitTest(n,[a,b])) {
      if(a!==2||b!==1)throw Error("unresolved prefix "+[n,a,b]);
      exceptions.push([a,b]);
    }
    for(let c of sparse) {
      if(c===a||c===b)continue;
      if(splitTest(n,[a,b,c])){split++;continue;}
      const check=compareTails(base,markCounts(n,[a,b,c]),n,3);
      if(check)throw Error(JSON.stringify({n,a,b,c,check}));
      explicit++;
    }
  }
  return {n,sparse:sparse.length,split,explicit,exceptPairs:exceptions};
}
function checkSwappedP4() {
  const natural=markCounts(10,[1,2],4),swapped=markCounts(10,[2,1],4);
  const differences=[];
  for(const key of new Set([...natural.keys(),...swapped.keys()])) {
    const delta=(swapped.get(key)||0)-(natural.get(key)||0);
    if(delta<0)throw Error("negative profile in swapped path");
    if(delta)differences.push([key,delta]);
  }
  return differences.sort((a,b)=>a[0]-b[0]);
}
module.exports={verifyOrder,checkSwappedP4};
if(require.main===module)console.log(JSON.stringify({swapped:checkSwappedP4(),orders:Array.from({length:31},(_,i)=>verifyOrder(i+10))},null,2));
