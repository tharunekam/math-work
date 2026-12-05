// Independent exact rank recurrence vs explicit independent-set enumeration; finite regression only.
function reserveAudit(maxN=5){
 const M=[0,2,5,8,13,17];const pc=x=>{let c=0;while(x){x&=x-1;c++}return c},bit=x=>31-Math.clz32(x&-x);
 const counts={graphs:0,feasiblePools:0,compatibleReserves:0,avoidanceChecks:0,saturatedChecks:0,positiveDeficitChecks:0,independentRankComparisons:0};
 for(let n=0;n<=maxN;n++){
 const edges=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);
 for(let mask=0;mask<1<<edges.length;mask++){
 let A=Array(n).fill(0),ok=true;
 for(let i=0;i<edges.length;i++)if(mask>>i&1){let [u,v]=edges[i];if(A[u]&A[v]){ok=false;break}A[u]|=1<<v;A[v]|=1<<u}
 if(!ok)continue;counts.graphs++;
 const all=(1<<n)-1,ind=new Uint8Array(1<<n),rank=new Uint8Array(1<<n);ind[0]=1;
 for(let m=1;m<=all;m++){let v=bit(m),r=m^(1<<v);ind[m]=ind[r]&&!(A[v]&r);rank[m]=Math.max(rank[r],1+rank[r&~A[v]])}
 let a=rank[all];
 for(let Z=0;Z<=all;Z++){
 let W=all^Z,labels=[];for(let p=W;;p=(p-1)&W){if(ind[p])labels.push(p);if(!p)break}
 function check(P){
 let union=P.reduce((x,y)=>x|y,0);
 for(let s=1;s<1<<P.length;s++){let U=0;for(let i=0;i<P.length;i++)if(s>>i&1)U|=P[i];if(pc(s)+rank[W&~U]>a)return}
 counts.feasiblePools++;let R=0;for(let t=Z;t;t&=t-1){let v=bit(t);if(!(A[v]&union))R|=1<<v}
 for(let T=R;;T=(T-1)&R){if(ind[T]){
 let slack=M[a]-pc(W)-pc(T)-P.length;if(slack<0)throw Error("negative slack");counts.compatibleReserves++;
 for(let B of labels)if(!(B&union)){
 let old=(W|T)&~B;
 let r=rank[old],b=0;for(let m=old;;m=(m-1)&old){if(ind[m])b=Math.max(b,pc(m));if(!m)break}
 if(r!==b)throw Error("rank discrepancy");counts.independentRankComparisons++;counts.avoidanceChecks++;
 if(a-r>slack)throw Error("reserve-side violation");
 if(slack===0)counts.saturatedChecks++;if(a>r)counts.positiveDeficitChecks++;
 }
 }if(!T)break}
 }
 for(let i=0;i<labels.length;i++){check([labels[i]]);for(let j=i;j<labels.length;j++)check([labels[i],labels[j]])}
 }
 }
 }
 return {...counts,maxN,passed:true}
}
console.log(JSON.stringify(reserveAudit(),null,2));
