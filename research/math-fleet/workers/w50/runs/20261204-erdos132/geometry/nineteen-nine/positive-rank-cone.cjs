'use strict';
/* Find an exact nonnegative dependence among necessary positive linear forms.
   Floating revised simplex selects a basis only. Bareiss determinants certify every rejection. */
function det(M){if(!M.length)return 1n;const a=M.map(r=>r.map(BigInt)),n=a.length;let d=1n,s=1n;
 for(let i=0;i<n-1;i++){let p=i;while(p<n&&!a[p][i])p++;if(p===n)return 0n;if(p!==i){[a[p],a[i]]=[a[i],a[p]];s=-s;}
  for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++){const t=a[j][k]*a[i][i]-a[j][i]*a[i][k];if(t%d)throw Error('Bareiss division');a[j][k]=t/d;}d=a[i][i];}
 return s*a[n-1][n-1];
}
function impossible(rows,K,limit=80){
 if(!rows.length)return false;const on=new Set(),cols=[];for(const r of rows){if(r.every(x=>x<=0))return true;if(r.every(x=>x>=0))continue;const k=r.join(',');if(!on.has(k)){on.add(k);cols.push(r);}}
 const m=cols.length;if(!m)return false;
 const tryGap=x=>cols.every(r=>r.reduce((s,c,i)=>s+c*x[i],0)>0);
 for(const g of [Array(K).fill(1),Array.from({length:K},(_,i)=>i+1),Array.from({length:K},(_,i)=>K-i),Array.from({length:K},(_,i)=>2**i)])if(tryGap(g))return false;
 const id=Array.from({length:K},(_,i)=>Array.from({length:K},(_,j)=>+(i===j)));
 cols.push(...id);const B=Array.from({length:K},(_,i)=>m+i),D=id.map(x=>x.slice()),used=new Set(B);
 for(let it=0;it<limit;it++){
  const cost=Array(K).fill(0);for(let i=0;i<K;i++)if(B[i]<m)for(let j=0;j<K;j++)cost[j]+=D[i][j];let entering=-1;
  for(let a=0;a<cols.length;a++)if(!used.has(a)){let r=a<m?1:0;for(let j=0;j<K;j++)r-=cost[j]*cols[a][j];if(r>1e-8){entering=a;break;}}if(entering<0)return false;
  const h=D.map(s=>s.reduce((v,x,j)=>v+x*cols[entering][j],0));let out=-1;
  for(let i=0;i<K;i++)if(h[i]>1e-8&&(out<0||B[i]<B[out]))out=i;
  if(out<0){const matrix=id.map((_,i)=>B.map(b=>cols[b][i])),base=det(matrix);if(!base)return false;
   const s=base>0n?1n:-1n,lambda=B.map((_,j)=>s*det(matrix.map((r,i)=>r.map((v,k)=>k===j?-cols[entering][i]:v))));
   if(lambda.some(x=>x<0n))return false;const mu=base*s;if(!cols[entering].every((x,i)=>lambda.reduce((t,y,j)=>t+y*BigInt(cols[B[j]][i]),mu*BigInt(x))===0n))return false;
   return entering<m||B.some((x,i)=>x<m&&lambda[i]>0n);
  }
  const p=h[out];for(let j=0;j<K;j++)D[out][j]/=p;for(let i=0;i<K;i++)if(i!==out){const t=h[i];for(let j=0;j<K;j++)D[i][j]-=t*D[out][j];}used.delete(B[out]);used.add(entering);B[out]=entering;
 }return false;
}
function diameterCone(forms,K=9){
 const lo=Array.from({length:1<<K},(_,m)=>32-Math.clz32(m&-m)),hi=Array.from({length:1<<K},(_,m)=>32-Math.clz32(m));
 return dom=>{const rows=[];for(const form of forms){const v=Array(K).fill(0);for(const [e,c]of form){const z=c>0?hi[dom[e]]:lo[dom[e]];for(let j=0;j<z;j++)v[j]+=c;}rows.push(v);}return !impossible(rows,K);};
}
module.exports={impossible,diameterCone};