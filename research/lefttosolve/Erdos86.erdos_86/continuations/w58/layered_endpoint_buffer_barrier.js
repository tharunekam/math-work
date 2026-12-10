"use strict";
function replay(){
 const assert=(c,m)=>{if(!c)throw new Error(m)};
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 const result={schema:1,dimensions:[],endpoint_face_checks:0,endpoint_row_checks:0,mask_checks:0,hybrid_face_checks:0,disjoint_conflict_checks:0,deletion_face_checks:0,buffer_checks:0,buffer_face_checks:0,perturbation_checks:0,perturbation_face_checks:0,path_checks:0,path_face_checks:0,nearest_label_checks:0};
 for(const k of [2,3]){
  const d=1<<k,n=d+k,N=1<<n,K=N/2,C=1<<(d-3),all=(1<<d)-1;
  const A=[],B=[],P=[],faces=[];
  for(let i=0;i<n;i++){
   const a=new Uint8Array(N),b=new Uint8Array(N),p=new Uint8Array(N);
   for(let x=0;x<N;x++){
    p[x]=1-(pop(x&~(1<<i))%2);
    if(i>=d){a[x]=b[x]=p[x];continue}
    const z=(x>>d)||1,j=i^z;
    a[x]=+(pop((x&all)&~((1<<i)|(1<<j)))%2===+(i>j));
    b[x]=1-a[x];
   }
   for(const row of [a,b,p]){
    let sum=0;
    for(let x=0;x<N;x++){assert(row[x]===row[x^(1<<i)],"undirected row");sum+=row[x];result.endpoint_row_checks++}
    assert(sum===N/2,"half row");
   }
   A.push(a);B.push(b);P.push(p);
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j))))faces.push([i,j,x]);
  const scan=(H,visit)=>{
   let full=0,empty=0;
   for(const [i,j,x] of faces){
    const u=x^(1<<i),v=x^(1<<j);
    const q=H[i][x]+H[i][v]+H[j][x]+H[j][u];
    if(q===4){full++;if(visit)visit(i,j,x,u,v)}
    if(q===0)empty++;
   }
   return [full,empty];
  };
  for(const H of [A,B]){const [f,e]=scan(H);assert(!f&&!e,"covered endpoints");result.endpoint_face_checks+=faces.length}
  const cross=(S,T)=>{
   let extra=0;
   for(let i=0;i<d;i++)if((S>>i&1)&&(T>>(i^1)&1))extra++;
   return (pop(S)*pop(T)+extra)*C;
  };
  const hybrid=(S,T,a=A,b=B)=>Array.from({length:n},(_,i)=>i>=d?a[i]:(S>>i&1)?b[i]:(T>>i&1)?a[i]:P[i]);
  let maxConflict=0;
  for(let S=0;S<=all;S++){
   const T=all^S,H=hybrid(S,T),D=H.map(row=>row.slice()),seen=new Set();
   const [f,e]=scan(H,(i,j,x,u,v)=>{
    for(const id of [i*N+x,i*N+v,j*N+x,j*N+u]){
     assert(!seen.has(id),"physical conflict disjointness");seen.add(id);result.disjoint_conflict_checks++;
    }
    D[i][x]=D[i][u]=0;
   });
   assert(f===cross(S,T)&&e===f,"exact full and empty formula");
   const [df]=scan(D);assert(df===0,"literal minimum deletion repair");
   result.mask_checks++;result.hybrid_face_checks+=faces.length;result.deletion_face_checks+=faces.length;maxConflict=Math.max(maxConflict,f);
  }
  const Ap=A.map(r=>r.slice()),Bp=B.map(r=>r.slice());let edits=0;
  for(let i=0;i<d;i++)for(const [tag,H] of [[0,Ap],[1,Bp]]){
   for(let x=0;x<N;x++)if(!(x>>i&1)&&H[i][x]&&((x*19+i*31+tag*13)%97===0)){
    H[i][x]=H[i][x^(1<<i)]=0;edits++;
   }
  }
  const ternary=3**d, codes=k===2?Array.from({length:ternary},(_,i)=>i):Array.from({length:192},(_,i)=>(i*137+23)%ternary);
  for(let code of codes){
   let S=0,T=0;
   for(let i=0;i<d;i++){let c=code%3;code=Math.floor(code/3);if(c===1)S|=1<<i;else if(c===2)T|=1<<i}
   const [f,e]=scan(hybrid(S,T));assert(f===cross(S,T)&&e===f,"parity buffer formula");
   result.buffer_checks++;result.buffer_face_checks+=faces.length;
   const [pf]=scan(hybrid(S,T,Ap,Bp));
   assert(pf<=f&&pf>=Math.max(0,f-edits),"endpoint edit robustness");
   result.perturbation_checks++;result.perturbation_face_checks+=faces.length;
  }
  let peakNearest=0,prevS=0,balanced=0;
  const path=[];
  for(let j=0;j<=d;j++)path.push(hybrid(0,all^((1<<j)-1)));
  for(let j=1;j<=d;j++)path.push(hybrid((1<<j)-1,0));
  for(const H of path){
   const [f,e]=scan(H);assert(!f&&!e,"covered parity path");
   let S=0,dist=0;
   for(let i=0;i<d;i++){
    let da=0,db=0,sum=0;
    for(let x=0;x<N;x++)if(!(x>>i&1)){da+=+(H[i][x]!==A[i][x]);db+=+(H[i][x]!==B[i][x]);sum+=H[i][x]}
    assert(sum===K/2&&da+db===K,"row mass/complement metric");
    if(db<da)S|=1<<i;dist+=Math.min(da,db);
   }
   assert(pop(S^prevS)<=1,"one-row path labels");prevS=S;
   assert(dist>=cross(S,all^S),"nearest hybrid barrier");
   if(pop(S)===d/2){assert(dist>=d*d*C/4,"balanced barrier");balanced++}
   peakNearest=Math.max(peakNearest,dist);
   result.path_checks++;result.path_face_checks+=faces.length;result.nearest_label_checks++;
  }
  assert(balanced>0,"balanced crossing");
  result.dimensions.push({k,d,n,K,ambient:n*K,faces:faces.length,per_layer_directed_conflicts:C,all_binary_masks:all+1,buffer_masks:codes.length,endpoint_deletions:edits,max_conflicts:maxConflict,balanced_lower:d*d*C/4,parity_path_peak_nearest:peakNearest});
 }
 return result;
}
console.log(JSON.stringify(replay()));
