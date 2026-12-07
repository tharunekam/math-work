// Exact exhaustive modular replay, independent of Lean.
function replay(){
 const results=[];
 for(const p of [3,5,7,11]){
  const mod=x=>((x%p)+p)%p, half=(p+1)/2, edges=[[0,2],[0,3],[1,2],[1,3],[2,3]];
  const sq=(a,b)=>mod((a[0]-b[0])**2+(a[1]-b[1])**2);
  const realized=new Set();
  let placements=0,tables=0,accepted=0,zeroResidual=0,squarePivot=0,rankOneNonsquare=0,comparisons=0;
  for(let x=0;x<p;x++)for(let y=0;y<p;y++)for(let z=0;z<p;z++)for(let w=0;w<p;w++){
   let P=[[0,0],[1,0],[x,y],[z,w]];
   realized.add(edges.map(([i,j])=>sq(P[i],P[j])).join(","));
   placements++;
  }
  for(let n=0;n<p**5;n++){
   let k=n; const v=[];for(let m=0;m<5;m++){v.push(k%p);k=Math.floor(k/p);}
   const D=Array.from({length:4},()=>Array(4).fill(0)); D[0][1]=D[1][0]=1;
   edges.forEach(([i,j],m)=>{D[i][j]=D[j][i]=v[m];});
   const X=D[0].map((d,i)=>mod(half*(1+d-D[1][i])));
   const G=D.map((row,i)=>row.map((d,j)=>mod(half*(D[0][i]+D[0][j]-d)-X[i]*X[j])));
   const zero=G.every(row=>row.every(g=>g===0)); let yes=zero, rank=false;
   for(let t=0;t<4;t++){
    let g=G[t][t];if(!g)continue;
    let ok=true;
    for(let i=0;i<4;i++)for(let j=0;j<4;j++){comparisons++;if(mod(G[i][j]*g-G[i][t]*G[j][t]))ok=false;}
    if(ok){rank=true;for(let r=1;r<p;r++)if(mod(r*r)===g)yes=true;}
   }
   if(yes!==realized.has(v.join(",")))throw Error("criterion mismatch p="+p+" table="+v);
   tables++; if(yes)accepted++; if(zero)zeroResidual++;else if(yes)squarePivot++;else if(rank)rankOneNonsquare++;
  }
  if(accepted!==realized.size)throw Error("count mismatch");
  results.push({p,placements,tables,accepted,zeroResidual,squarePivot,rankOneNonsquare,comparisons});
 }
 return {scope:"Exhaustive normalized four-site tables; diagonal zero, symmetric, d01=1; repeated sites allowed",results,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
