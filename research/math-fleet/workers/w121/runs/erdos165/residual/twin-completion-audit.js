function audit(){
 const pc=x=>{let c=0;while(x){x&=x-1;c++}return c};
 function profile(a){
  const n=a.length,m=1<<n,ind=new Uint8Array(m),rank=new Uint8Array(m);ind[0]=1;
  for(let s=1;s<m;s++){let b=s&-s,v=31-Math.clz32(b),r=s^b;ind[s]=ind[r]&&!(a[v]&r)?1:0;rank[s]=Math.max(rank[r],1+rank[r&~a[v]])}
  return {ind,rank};
 }
 function triangleFree(a){for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)if((a[i]>>j&1)&&(a[i]&a[j]))return false;return true}
 function addTwins(a,P,t){let n=a.length,b=a.concat(Array(t).fill(P));for(let i=0;i<n;i++)if(P>>i&1)for(let j=0;j<t;j++)b[i]|=1<<(n+j);return b}
 let graphs=0,ports=0,checks=0;
 for(let n=0;n<=5;n++){let E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);for(let g=0;g<1<<E.length;g++){let a=Array(n).fill(0);for(let k=0;k<E.length;k++)if(g>>k&1){let [i,j]=E[k];a[i]|=1<<j;a[j]|=1<<i}if(!triangleFree(a))continue;graphs++;let {ind,rank}=profile(a),full=(1<<n)-1;for(let P=0;P<=full;P++){if(!ind[P])continue;ports++;for(let t=0;t<=3;t++){let b=addTwins(a,P,t);if(!triangleFree(b))throw Error("triangle");let actual=profile(b).rank[(1<<b.length)-1],expected=t?Math.max(rank[full],t+rank[full^P]):rank[full];if(actual!==expected)throw Error("rank");checks++}}}}
 const a=Array(13).fill(0);for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)if([1,5,8,12].includes((j-i+13)%13)){a[i]|=1<<j;a[j]|=1<<i}
 const N=[1097,1170,2324,2720,4138,4676],privateProfile=profile(a);if(!triangleFree(a)||privateProfile.rank[8191]!==4||N.some(m=>!privateProfile.ind[m]))throw Error("private");
 const histogram=Array(5).fill(0),minHits=Array(5).fill(7);
 for(let S=0;S<8192;S++)if(privateProfile.ind[S]){let k=pc(S),h=N.filter(m=>m&S).length;histogram[k]++;minHits[k]=Math.min(minHits[k],h);if(h<k)throw Error("Hall")}
 let b=a.concat(N);for(let i=0;i<13;i++)for(let j=0;j<6;j++)if(N[j]>>i&1)b[i]|=1<<(13+j);
 // Independent direct subset enumeration on all 19 vertices, not the Hall formula or rank DP.
 let directRank=0,independentSets=0;
 for(let S=0;S<1<<19;S++){let independent=true;for(let v=0;v<19;v++)if((S>>v&1)&&(b[v]&S)){independent=false;break}if(independent){independentSets++;directRank=Math.max(directRank,pc(S))}}
 if(!triangleFree(b)||directRank!==6)throw Error("direct gadget");
 return {maxLabelledGraphOrder:5,triangleFreeGraphs:graphs,independentPorts:ports,exactTwinRankComparisons:checks,privateSubsets:8192,privateIndependentSetsBySize:histogram,minHitPortsBySize:minHits,augmentedSubsets:1<<19,augmentedIndependentSets:independentSets,augmentedRank:directRank,passed:true}
}
console.log(JSON.stringify(audit(),null,2));
