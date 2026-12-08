"use strict";
function squaredConeInfeasible(facets, bound=1200){
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const collect=(map,row,strict)=>{
    let base=row.reduce(gcd,0);
    if(!base)return strict;
    if(row.every(x=>x<=0))return true;
    if(row.every(x=>x>=0))return false;
    if(base!==1)row=row.map(x=>x/base);
    const key=row.join(",");if(map.get(key)?.strict!==true)map.set(key,{row,strict});
    return false;
  };
  let table=new Map();
  for(const {row,strict} of facets)if(collect(table,row,strict))return true;
  let A=[...table.values(),...Array.from({length:8},(_,i)=>({row:Array.from({length:8},(_,j)=>+(i===j)),strict:true}))];
  while(A.length&&A[0].row.length){
    const n=A[0].row.length;let best=Infinity,col=0;
    for(let i=0;i<n;i++){let p=0,q=0;for(const {row} of A){p+=row[i]>0;q+=row[i]<0;}if(p*q<best){best=p*q;col=i;}}
    const next=new Map(),pos=[],neg=[];
    for(const v of A){if(v.row[col]>0)pos.push(v);else if(v.row[col]<0)neg.push(v);else if(collect(next,v.row.filter((_,i)=>i!==col),v.strict))return true;}
    // A bounded subset of eliminants is a sound relaxation.
    pos.sort((x,y)=>x.row.reduce((a,b)=>a+Math.abs(b),0)-y.row.reduce((a,b)=>a+Math.abs(b),0));
    neg.sort((x,y)=>x.row.reduce((a,b)=>a+Math.abs(b),0)-y.row.reduce((a,b)=>a+Math.abs(b),0));
    if(best>bound){const k=Math.max(1,Math.floor(Math.sqrt(bound)));pos.length=Math.min(pos.length,k);neg.length=Math.min(neg.length,k);}
    for(const a of pos)for(const b of neg){
      const z=gcd(a.row[col],-b.row[col]),p=-b.row[col]/z,q=a.row[col]/z;
      let v=a.row.map((x,i)=>x*p+b.row[i]*q);if(v.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1e6))continue;v.splice(col,1);
      if(collect(next,v,a.strict||b.strict))return true;
    }
    A=[...next.values()];
    // Each remaining coordinate is still a strictly positive squared-distance gap.
    if(n>1)for(let i=0;i<n-1;i++)A.push({row:Array.from({length:n-1},(_,j)=>+(i===j)),strict:true});
  }
  return false;
}
function makeSquaredEndpointCone(m,edgeList){
 const pair=Array.from({length:m},()=>Array(m).fill(-1));let n=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)pair[i][j]=pair[j][i]=n++;
 const per=[];
 for(let w=1;w<1<<m;w++){let v=[];for(let i=0;i<m;i++)if((w>>i)&1)v.push(i);if(v.length<m-2||v.length<3)continue;
   const sides=v.map((x,j)=>pair[x][v[(j+1)%v.length]]),edges=[];for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)edges.push(pair[v[i]][v[j]]);per.push({sides,edges});
 }
 const aff=[];
 for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++)
   for(const [x,y,z,t,cross] of [[a,b,c,d,false],[a,d,b,c,false],[a,c,b,d,true]]){
     aff.push({terms:[[pair[x][z],1],[pair[x][t],1],[pair[y][z],1],[pair[y][t],1],[pair[x][y],-1],[pair[z][t],-1]],strict:!cross});
   }
 const edgeSet=new Set(edgeList),half=m/2,op=i=>(i+half)%m;
 if(Number.isInteger(half)&&Array.from({length:half},(_,i)=>edgeSet.has(pair[i][op(i)])).every(Boolean)){
   // Every oriented matching direction lies strictly between its two neighbours on the direction circle.
   const dot=(i,j,sgn)=>[[pair[i][op(j)],sgn],[pair[op(i)][j],sgn],[pair[i][j],-sgn],[pair[op(i)][op(j)],-sgn]];
   for(let i=0;i<half;i++)for(let a=1;a<half;a++)for(let b=a+1;b<half;b++){
     let j=(i+a)%m,k=(i+b)%m;
     aff.push({terms:[...dot(i,j,1),...dot(i,k,-1)],strict:true});
   }
   const antipodal=pair[0][half];
   for(let subset=1;subset<1<<half;subset++){
     const V=[];for(let i=0;i<half;i++)if(subset&(1<<i))V.push(i);
     const k=V.length;if(k<3)continue;
     const walk=[...V,V[0]+half],around=[];
     for(let t=0;t<k;t++)around.push(...dot(walk[t],walk[t+1],1));
     aff.push({terms:[...around,[antipodal,-2*(k-2)]],strict:true});
     // Pairwise averaging shows sum cos(theta_j) <= k*cos(pi/k).
     const top={3:[3,2],4:[283,100],5:[81,20],6:[26,5]}[k];
     if(top){const [num,den]=top;aff.push({terms:[[antipodal,2*num],...around.map(([e,c])=>[e,-den*c])],strict:k!==3});}
   }
 }
 return function facets(domains){
   const lo=domains.map(v=>32-Math.clz32(v&-v)),hi=domains.map(v=>32-Math.clz32(v));
   const res=[];
   for(const {terms,strict} of aff){const delta=Array(9).fill(0);for(const [e,c] of terms){const r=c>0?hi[e]:lo[e];delta[0]+=c;delta[r]-=c;}
     let sum=0;const row=delta.slice(0,8).map(x=>sum+=x);if(!row.every(x=>x>=0)||strict&&row.every(x=>x===0))res.push({row,strict});
   }
   for(const {sides,edges} of per){
     let max=0;for(const e of edges)max=Math.max(max,hi[e]);
     const row=Array.from({length:8},(_,j)=>{let c=0;for(const e of sides)c+=lo[e]>j;return 484*(max>j)-49*c*c;});res.push({row,strict:true});
   }
   return res;
 };
}
module.exports={makeSquaredEndpointCone,squaredConeInfeasible};
