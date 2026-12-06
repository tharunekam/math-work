"use strict";
// Independently evaluate every corner vertex by processing boundary rows
// in order. Unmatched interior columns are identical copies of a left or
// right endpoint; their factorials restore their labels after the sweep.
function permute(k){if(k===0)return [[]];const p=[];for(const q of permute(k-1))for(let i=0;i<k;i++)p.push([...q.slice(0,i),k-1,...q.slice(i)]);return p;}
function setup(k,T){
 const m=2*k,n=m+1+T,B=[...Array(k).keys(),...Array.from({length:k},(_,i)=>n-k+i)],count=1<<m;
 const pop=new Uint8Array(count),factor=[1n];for(let i=1;i<=m;i++)factor[i]=factor[i-1]*BigInt(i);
 const left=B.map(i=>BigInt(Math.abs(i-k))),right=B.map(i=>BigInt(Math.abs(i-(n-k-1)))),ends=Array(count);ends[0]=[1n];
 for(let mask=1;mask<count;mask++){const bit=mask&-mask,j=31-Math.clz32(bit),w=ends[mask^bit],v=Array(w.length+1).fill(0n);
  pop[mask]=1+pop[mask^bit];for(let a=0;a<w.length;a++){v[a]+=w[a]*right[j];v[a+1]+=w[a]*left[j];}ends[mask]=v;}
 return {k,m,n,B,count,pop,factor,left,right,ends};
}
function residuals(X,permutation){
 const {k,m,n,B,count,pop,factor,left,right,ends}=X,full=count-1;let cur=Array(count);cur[0]=[1n];
 for(let i=0;i<m;i++){
  const next=Array(count),row=B.map(x=>{const d=Math.abs(B[i]-x);return BigInt(d<n-k?d:n-k+permutation[d-n+k]);});
  for(let mask=0;mask<count;mask++){const v=cur[mask];if(!v)continue;let out=next[mask];if(!out)out=next[mask]=Array(v.length+1).fill(0n);
   for(let b=0;b<v.length;b++){out[b]+=right[i]*v[b];out[b+1]+=left[i]*v[b];}
   for(let bits=full^mask;bits;bits&=bits-1){const bit=bits&-bits,j=31-Math.clz32(bit),w=row[j];if(!w)continue;
    let u=next[mask|bit];if(!u)u=next[mask|bit]=Array(v.length).fill(0n);for(let b=0;b<v.length;b++)u[b]+=w*v[b];}
  }cur=next;
 }
 const ans=Array.from({length:m+1},(_,p)=>Array((p+1)**2).fill(0n));
 for(let mask=0;mask<count;mask++)if(cur[mask]){
  const p=m-pop[mask],rr=ends[full^mask],cc=cur[mask];for(let a=0;a<=p;a++)for(let b=0;b<=p;b++)ans[p][a*(p+1)+b]+=rr[a]*cc[b];
 }
 for(let p=0;p<=m;p++)for(let a=0;a<=p;a++)for(let b=0;b<=p;b++)ans[p][a*(p+1)+b]*=factor[a]*factor[p-a]*factor[b]*factor[p-b];
 return ans;
}
function direct(n,perm){
 const k=perm.length,masks=1<<n,dp=Array(masks).fill(0n);dp[0]=1n;for(let u=1;u<masks;u++){let sz=0;for(let v=u;v;v&=v-1)sz++;
  for(let v=u;v;v&=v-1){const bit=v&-v,j=31-Math.clz32(bit),dis=Math.abs(sz-1-j);dp[u]+=dp[u^bit]*BigInt(dis<n-k?dis:n-k+perm[dis-n+k]);}
 }return dp[masks-1];
}
function checked(k,part=0,parts=1){
 const m=2*k,identity=[...Array(k).keys()],ps=permute(k).filter(p=>p.some((v,i)=>i!==v)).filter((_,i)=>i%parts===part);
 const all=ps.map(()=>Array.from({length:m+1},(_,p)=>Array.from({length:(p+1)**2},()=>[])));
 for(let T=0;T<=2*m;T++){const X=setup(k,T),natural=residuals(X,identity);
  ps.forEach((v,z)=>{const alt=residuals(X,v);alt.forEach((vv,p)=>vv.forEach((value,i)=>all[z][p][i].push(value-natural[p][i])));});}
 let coefficients=0,zeros=0,negative=0,badVertices=0,polynomials=0;const issues=[],details=[];
 for(let z=0;z<ps.length;z++){const per=ps[z];let lo=null;
  for(let p=0;p<=m;p++)for(let j=0;j<(p+1)**2;j++){
   const values=all[z][p][j];let f=values.slice(0,m+p+1);polynomials++;
   if(values.some(v=>v<0n))badVertices++;for(let d=0;d<=m+p;d++){const x=f[0];coefficients++;if(x===0n)zeros++;if(x<0n){negative++;if(issues.length<8)issues.push({per,p,j,d,value:String(x)});}
    f=f.slice(1).map((v,i)=>v-f[i]);}
  }
  const small=[];for(let n=k+1;n<=m+1;n++){const diff=direct(n,per)-direct(n,identity);if(lo===null||diff<lo)lo=diff;small.push(String(diff));}
  details.push({perm:per.join(''),small,constantBoundary:String(all[z][0][0][0])});
 }
 return {k,part,parts,permutations:ps.length,polynomials,coefficients,zeros,negative,badVertices,issues,details};
}
module.exports={setup,residuals,permute,direct,checked};
if(require.main===module){const [k,part='0',parts='1']=process.argv.slice(2);console.log(JSON.stringify(checked(Number(k),Number(part),Number(parts))));}