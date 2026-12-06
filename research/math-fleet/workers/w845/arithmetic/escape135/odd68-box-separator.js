"use strict";
const {signRows,product}=require("./frozen-raw-search");
// Return a separating integer linear functional, if located, for the exact
// box relaxation. Failure to locate a separator is inconclusive.
function separate(words,B,N,reference,iters=120){
 if(N>=2*(B+1))throw Error("not an affine tail");
 const fix=signRows(words,B),R=product(fix,N).slice(B+1),t=N-B;
 let P=Array(N+1).fill(0);P[0]=1;
 for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)P[n]^=P[n-k];
 const cuts=[[75,1],[91,3],[105,5]];
 const fresh=[];
 for(let d=B+1;d<=N;d++)for(let k=1;k<=9;k++)if(d%k===0)fresh.push({d,k});
 const width=[];
 for(const [h,m]of cuts){
  let fixedChanges=0;
  for(let k=1;k<=9;k+=2)for(let j=1;j*k<=Math.min(h,B);j++)
   if(words[k-1][j-1]!==reference[k-1][j-1])fixedChanges++;
  const num=fresh.filter(v=>v.d<=h&&v.k%2===1).length;
  const need=Math.max(0,m-fixedChanges);
  if(need>num)return {impossible_by_count:true};
  width.push(num-need);R.push(need);
 }
 const co=fix.map((_,i)=>product(fix,N-B-1,i)),V=[];
 function col(v){
  let ns=[],vs=[],norm=0;
  for(let i=0;i<v.length;i++)if(v[i]!==0){ns.push(i);vs.push(v[i]);norm+=v[i]*v[i];}
  if(norm)V.push({ns,vs,norm});
 }
 for(const {d,k}of fresh){const v=Array(t+3).fill(0);
  for(let n=d;n<=N;n++)v[n-B-1]=co[k-1][n-d];
  for(let j=0;j<3;j++)if(d<=cuts[j][0]&&k%2===1)
    v[t+j]=reference[k-1][d/k-1]==="+"?1:-1;
  col(v);
 }
 for(let n=B+1;n<=N;n++)if(P[n]){const a=Array(t+3).fill(0);a[n-B-1]=1;col(a);}
 for(let j=0;j<3;j++)if(width[j]){const a=Array(t+3).fill(0);a[t+j]=width[j];col(a);}
 const X=new Float64Array(V.length),r=Float64Array.from(R);
 function form(y){let left=0,bound=0;
  for(let j=0;j<R.length;j++)left+=y[j]*R[j];
  for(const {ns,vs}of V){let dot=0;for(let j=0;j<ns.length;j++)dot+=y[ns[j]]*vs[j];bound+=Math.abs(dot);}
  if(!Number.isSafeInteger(left)||!Number.isSafeInteger(bound))throw Error("overflow");
  return {left,bound,margin:Math.abs(left)-bound};
 }
 for(let it=0;it<iters;it++){
  let moved=0;
  for(let pass=0;pass<V.length;pass++){
   const i=(it%2===0)?pass:V.length-pass-1,{ns,vs,norm}=V[i];
   let dot=0;for(let j=0;j<ns.length;j++)dot+=r[ns[j]]*vs[j];
   const a=Math.max(-1,Math.min(1,X[i]-dot/norm)),diff=a-X[i];if(!diff)continue;
   X[i]=a;moved+=Math.abs(diff);for(let j=0;j<ns.length;j++)r[ns[j]]+=diff*vs[j];
  }
  if(it%12===11||it===iters-1||moved<1e-8){
   const max=Math.max(...r.map(Math.abs));if(max<1e-7)break;
   const y=Array.from(r,s=>Math.round(200000*s/max)),v=form(y);
   if(v.margin>0)return {y,...v,iterations:it+1};
   if(moved<1e-8)break;
  }
 }
 return null;
}
module.exports={separate};