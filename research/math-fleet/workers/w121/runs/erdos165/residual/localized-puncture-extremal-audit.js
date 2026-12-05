// Targeted exact checks on the 8- and 13-vertex Ramsey extremal circulants.
function targeted() {
 const results=[];
 for(const [n,dist,a] of [[8,[1,4],3],[13,[1,5],4]]){
  const A=Array(n).fill(0);for(let v=0;v<n;v++)for(let d of dist){A[v]|=1<<((v+d)%n);A[v]|=1<<((v+n-d)%n)}
  const all=(1<<n)-1, pc=x=>{let c=0;while(x){x&=x-1;c++}return c},bit=x=>31-Math.clz32(x&-x);
  const ind=new Uint8Array(1<<n),rank=new Uint8Array(1<<n);ind[0]=1;
  for(let m=1;m<=all;m++){const v=bit(m),r=m^(1<<v);ind[m]=ind[r]&&!(A[v]&r);rank[m]=Math.max(rank[r],1+rank[r&~A[v]])}
  if(rank[all]!==a||A.some((v,i)=>A.some((w,j)=>(v&(1<<j))&&(v&w))))throw Error("not extremal triangle-free");
  let summary={n,dist,a,independentPunctures:0,localSupports:0,labels:0,distinctPairs:0,distinctTriples:0,actualGrafts:0,first:null};
  for(let Z=1;Z<=all;Z++)if(ind[Z]&&pc(Z)>=2){
   summary.independentPunctures++;
   const W=all^Z,indW=[];for(let P=W;;P=(P-1)&W){if(ind[P])indW.push(P);if(!P)break}
   for(let C=(Z-1)&Z;C;C=(C-1)&Z){let r=pc(C);if(r>2)continue;summary.localSupports++;
    const T=Z^C;let forbidden=0;for(let t=T;t;t&=t-1)forbidden|=A[bit(t)];
    const labels=indW.filter(P=>!(P&forbidden)&&a-rank[W&~P]>=r);summary.labels+=labels.length;
    function test(P){
     if(rank[W&~P.reduce((x,y)=>x|y,0)]!==a-r)throw Error("local joint rank");
     // Independently enumerate all independent subsets of the actual graft.
     let B=A.slice(),q=P.length;for(let i=0;i<q;i++){B.push(P[i]|T);for(let m=P[i]|T;m;m&=m-1)B[bit(m)]|=1<<(n+i)}
     let mask=W|T|(((1<<q)-1)<<n),best=0;
     for(let m=mask;;m=(m-1)&mask){if(pc(m)>best){let ok=true;for(let t=m;t;t&=t-1){let v=bit(t);if(B[v]&m){ok=false;break}}if(ok)best=pc(m)}if(!m)break}
     if(best<=a)throw Error("oversized graft");
     summary.actualGrafts++;
     if(!summary.first)summary.first={Z,C,P,rank:a-r,actualGraftRank:best};
    }
    for(let i=0;i<labels.length;i++)for(let j=i+1;j<labels.length;j++){
     if(r===1){summary.distinctPairs++;test([labels[i],labels[j]])}
     else for(let k=j+1;k<labels.length;k++){summary.distinctTriples++;test([labels[i],labels[j],labels[k]])}
    }
   }
  }
  results.push(summary)
 }
 return {results,passed:true}
}
console.log(JSON.stringify(targeted(),null,2));
