// Independent replayer for a contradiction under one extra signed family.
// Scans the physical domain to find newly positive pivots after each union pass.
// Signed sums are applied to physical pairs directly, scanning the axes in reverse.
export function independentLineHorn(g,bareClasses,flags,given) {
 const {n,add,sub,opp,rep}=g,V=flags.length,initial=new Uint32Array(bareClasses),labels=new Uint8Array(V);
 const root=(A,i)=>{let b=i;while(A[b]!==b)b=A[b];while(i!==b){let j=A[i];A[i]=b;i=j;}return b;};
 const signed=assignments=>{const D=new Int16Array(n).fill(-1);for(const[d,t]of assignments)for(const a of t?[rep[d],rep[add(d,t)],rep[sub(d,t)]]:[rep[d]]){
   if(D[a]>=0&&D[a]!==t)throw Error('contradictory signed hypothesis');D[a]=D[opp[a]]=t;
  }return Array.from({length:n-1},(_,i)=>n-1-i).filter(d=>D[d]>=0).map(d=>[d,D[d]]);};
 function join(A,L,p,x,y){let u=root(A,x),v=root(A,y);if(u===v)return null;
  if(L[u]&&L[v]&&L[u]!==L[v])return {kind:'opposite membership labels',pivot:p,points:[x,y],former_labels:[L[u],L[v]]};
  if(u>v)[u,v]=[v,u];A[u]=v;L[v]|=L[u];return null;
 }
 function activate(A,L,start,already,firstTable,table){
  let newPoints=start,iterations=0,active=0;const counts=new Uint8Array(V/n);
  for(const i of already)counts[i/n|0]++;const lit=new Uint8Array(V);for(const i of already)lit[i]=1;
  do{const rules=iterations++===0?firstTable:table;for(let j=newPoints.length-1;j>=0;j--){const p=newPoints[j],x=p%n,base=p-x;
     for(const [d,t]of rules){const y=add(x,d),z=sub(t,add(x,y));if(y>=z)continue;const h=join(A,L,p,base+y,base+z);if(h)return {conflict:h,iterations};}
   }
   newPoints=[];for(let i=V-1;i>=0;i--){const a=root(A,i);if(L[a]!==1||lit[i])continue;lit[i]=1;newPoints.push(i);active++;if(++counts[i/n|0]>27)return {conflict:{kind:'more than 27 certified interior points',fragment:i/n|0,last:i%n},iterations};}
  }while(newPoints.length);
  return {iterations,lit,active};
 }
 for(let i=V-1;i>=0;i--){if(!flags[i])continue;const a=root(initial,i);if(labels[a]&&labels[a]!==flags[i])throw Error('input label disagreement');labels[a]=flags[i];}
 const baselinePoints=[];for(let i=0;i<V;i++)if(labels[root(initial,i)]===1)baselinePoints.push(i);
 const known=signed(given),base=activate(initial,labels,baselinePoints,baselinePoints,known,known);
 if(base.conflict)return {base_conflict:base.conflict};
 const positives=[];for(let i=0;i<V;i++)if(base.lit[i])positives.push(i);
 function verify(d,t){
  const A=new Uint32Array(initial),L=new Uint8Array(labels),s=signed([[d,t]]);
  return activate(A,L,positives,positives,s,[...known,...s]);
 }
 return {verify,permanent_positives:positives.length};
}
