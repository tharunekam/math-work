"use strict";
// Scan a linearly ordered bipartite matching. A distance is counted by
// choosing one of the unit gaps crossed by the matched edge.
function gapTranslate(A,U,L){
 const stride=L+1;
 for(let first=0;first<U;first++)for(let i=U-1;i>=first;i--)
  for(let j=0;j<=L;j++)A[i*stride+j]+=A[(i+1)*stride+j];
 for(let first=0;first<L;first++)for(let j=L-1;j>=first;j--)
  for(let i=0;i<=U;i++)A[i*stride+j]+=A[i*stride+j+1];
}
function distanceMinor(n,deletedRows=[],deletedCols=[]){
 if(!Number.isInteger(n)||n<0)throw Error('invalid matrix size');
 const R=Array(n).fill(true),C=Array(n).fill(true);
 function erase(a,d){for(const i of d){if(!Number.isInteger(i)||i<0||i>=n||!a[i])throw Error('invalid deleted index');a[i]=false;}}
 erase(R,deletedRows);erase(C,deletedCols);if(deletedRows.length!==deletedCols.length)throw Error('nonsquare minor');
 const rf=Array(n+1).fill(0),cf=rf.slice();for(let i=n-1;i>=0;i--){rf[i]=rf[i+1]+Number(R[i]);cf[i]=cf[i+1]+Number(C[i]);}
 let current=new Map([[0,{u:0,l:0,v:[1n]}]]);
 for(let at=0;at<n;at++){
  const out=new Map();function block(u,l){if(u>cf[at+1]||l>rf[at+1])return null;const key=u*(n+1)+l;if(!out.has(key))out.set(key,{u,l,v:Array((u+1)*(l+1)).fill(0n)});return out.get(key);}
  for(const {u,l,v}of current.values()){
   for(const row of (R[at]?[1,-1]:[0]))for(const col of (C[at]?[1,-1]:[0])){
    // +1 opens this endpoint. -1 closes an old marked opposite endpoint.
    const uu=u+Number(row===1)-Number(col===-1),ll=l+Number(col===1)-Number(row===-1);
    if(uu<0||ll<0)continue;const dest=block(uu,ll);if(!dest)continue;
    for(let i=0;i<=u;i++)for(let j=0;j<=l;j++){
     const choices=(row===-1?l-j:1)*(col===-1?u-i:1);if(!choices)continue;
     const value=v[i*(l+1)+j];if(value===0n)continue;
     const p=(i+Number(row===1))*(ll+1)+j+Number(col===1);
     dest.v[p]+=choices===1?value:BigInt(choices)*value;
    }
   }
  }
  if(at+1<n)for(const {u,l,v}of out.values())gapTranslate(v,u,l);current=out;
 }
 return current.get(0)?.v[0]||0n;
}
function outerSwap(n){
 if(n<3)throw Error('two positive bands required');const cells=[];
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){const d=Math.abs(i-j);if(d===n-2||d===n-1)cells.push([i,j,d===n-2?1:-1]);}
 const R=[],C=[],terms=new Map(),occ=new Set();let configurations=0;
 function canonical(r,c){const rev=a=>a.map(x=>n-1-x).sort((a,b)=>a-b),key=(a,b)=>a.join(',')+'/'+b.join(',');return [key(r,c),key(c,r),key(rev(r),rev(c)),key(rev(c),rev(r))].sort()[0];}
 function rec(pos,sign){if(pos===cells.length){
  if(R.length){configurations++;const r=R.slice().sort((a,b)=>a-b),c=C.slice().sort((a,b)=>a-b),key=canonical(r,c);const t=terms.get(key)||{r,c,coefficient:0};t.coefficient+=sign;terms.set(key,t);}return;}
  rec(pos+1,sign);const [r,c,v]=cells[pos];if(R.includes(r)||C.includes(c))return;R.push(r);C.push(c);rec(pos+1,sign*v);R.pop();C.pop();
 }
 rec(0,1);let diff=0n;for(const t of terms.values())if(t.coefficient)diff+=BigInt(t.coefficient)*distanceMinor(n,t.r,t.c);
 const natural=distanceMinor(n);return {n,natural:String(natural),swap:String(natural+diff),difference:String(diff),configurations,distinct:terms.size};
}
module.exports={distanceMinor,outerSwap,gapTranslate};