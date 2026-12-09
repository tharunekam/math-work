function verify(){
 const D=x=>Array.from({length:4},(_,i)=>Math.floor(x/3**i)%3);
 const E=a=>a.reduce((s,x,i)=>s+((x%3+3)%3)*3**i,0);
 function mul(a,b){const t=Array(7).fill(0);for(let i=0;i<4;i++)for(let j=0;j<4;j++)t[i+j]+=a[i]*b[j];for(let k=6;k>=4;k--){t[k-4]+=t[k];t[k-3]-=t[k]}return t.slice(0,4)}
 const A=Array.from({length:81},(_,i)=>Array.from({length:81},(_,j)=>E(D(i).map((x,k)=>x+D(j)[k]))));
 const M=Array.from({length:81},(_,i)=>Array.from({length:81},(_,j)=>E(mul(D(i),D(j)))));
 const N=A.map(row=>row.indexOf(0)),I=M.map(row=>row.indexOf(1)),C=M.map((_,i)=>{let a=1;for(let k=0;k<9;k++)a=M[a][i];return a});
 const assert=(c,msg)=>{if(!c)throw Error(msg)};
 assert(M[75][75]===2 && C[75]===75,"quadratic parameter residue");
 const P=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[0],-a[1]], S=(a,b)=>P(a,neg(b)), T=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]+3*a[1]*b[1]],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 const red=([a,b])=>A[(a%3+3)%3][M[(b%3+3)%3][75]];
 const positive=([a,b])=>[[38,39],[261,262]].every(([l,h])=>100*a+b*(b>=0?l:h)>0);
 const cases=[
 {pts:[0,1,3,5,10,23,27,29,34,43,57],v:[[1,0],[-1,3],[1,2],[-1,5],[0,1],[1,1],[-1,4]],det:[-4,11]},
 {pts:[0,1,3,11,14,35,39,43,56,65,71],v:[[1,0],[8,-3],[4,-1],[11,-4],[15,-5],[1,1],[29,-11]],det:[11,-4]}];
 const labels=[1,2,43,44,75,76,77],out=[];
 for(const {pts,v,det} of cases){
   const n=pts.length,cols=2*n+v.length,rows=[],counts=Object.fromEntries(labels.map(r=>[r,0]));
   const label=(i,j)=>{let x=A[pts[i]][N[pts[j]]];return M[x][C[x]]};
   const d=(i,j)=>i===j?[0,0]:v[labels.indexOf(label(i,j))];
   const g=(i,j)=>S(P(d(0,i),d(0,j)),d(i,j));
   assert(pts[2]!==C[pts[2]],"unit split chart");
   assert(v.every((a,i)=>red(a)===labels[i]&&positive(a)),"positive distances and residues");
   const delta=S(T(g(1,1),g(2,2)),T(g(1,2),g(2,1)));
   assert(eq(delta,det)&&positive(delta)&&red(delta)!==0,"positive unit doubled Gram determinant");
   let identities=0;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){
     const rhs=P(S(T(T(g(i,1),g(j,1)),g(2,2)),T(P(T(g(i,1),g(j,2)),T(g(i,2),g(j,1))),g(1,2))),T(T(g(i,2),g(j,2)),g(1,1)));
     assert(eq(T(delta,g(i,j)),rhs),"Gram identity "+i+","+j);identities++;
   }
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){
     const dx=A[pts[i]][N[pts[j]]],dy=C[dx],r=label(i,j);counts[r]++;
     let row=Array(cols).fill(0);row[2*i]=dy;row[2*i+1]=dx;row[2*j]=N[dy];row[2*j+1]=N[dx];row[2*n+labels.indexOf(r)]=2;rows.push(row);
   }
   for(let k of [0,1,2,3,2*n]){let row=Array(cols).fill(0);row[k]=1;rows.push(row)}
   let rank=0;
   for(let k=0;k<cols;k++){
     let p=rows.findIndex((r,i)=>i>=rank&&r[k]);if(p<0)continue;
     [rows[rank],rows[p]]=[rows[p],rows[rank]];
     const q=I[rows[rank][k]];rows[rank]=rows[rank].map(x=>M[q][x]);
     for(let i=rank+1;i<rows.length;i++){let c=N[rows[i][k]];rows[i]=rows[i].map((x,j)=>A[x][M[c][rows[rank][j]]])}rank++;
   }
   assert(rank===cols,"full rank");
   out.push({pts,labels,v,det,identities,rank,cols,counts,rare:Object.values(counts).filter(x=>x<=n).length});
 }
 return out;
}
console.log(JSON.stringify(verify(),null,2));
