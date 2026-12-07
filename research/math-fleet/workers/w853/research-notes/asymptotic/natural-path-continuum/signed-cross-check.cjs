"use strict";
const Z=0n;
function gcd(a,b){if(a<0n)a=-a;while(b){const x=a%b;a=b;b=x;}return a;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);const h=gcd(a,b);return [a/h,b/h];}
function add([a,b],[c,d]){return q(a*d+b*c,b*d);}
function mul([a,b],[c,d]){return q(a*c,b*d);}
function sum(arr){return arr.reduce((s,x)=>s+x,0n);}
const f=k=>k<2?1n:BigInt(k)*f(k-1), pairDen=m=>(2n**BigInt(m))*f(m);
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const MM=(A,B)=>A.map(row=>tr(B).map(col=>sum(row.map((x,i)=>x*col[i]))));
function eye(n){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));}
const pow=(A,K)=>{const a=[eye(A.length)];for(let j=1;j<=K;j++)a[j]=MM(a[j-1],A);return a;};
function pOne(n){return new Map([[Array(n).fill(0).join(","),1n]]);}
function pMul(a,b){const out=new Map();for(const [k,x] of a)for(const [l,y] of b){const j=k.split(",").map(Number),i=l.split(",").map(Number),id=i.map((v,m)=>v+j[m]).join(",");out.set(id,(out.get(id)||0n)+x*y);}return out;}
function polySum(a,b){const p=new Map(a);for(const [k,v]of b)p.set(k,(p.get(k)||0n)+v);return p;}
function polys(rows,j,n){let total=new Map();for(const row of rows){let h=pOne(n),s=new Map();row.forEach((v,a)=>{const k=Array(n).fill(0);k[a]=1;s.set(k.join(","),v);});for(let k=0;k<j;k++)h=pMul(h,s);total=polySum(total,h);}return total;}
function pPowers(a,k,n){let out=[pOne(n)];for(let j=1;j<=k;j++)out[j]=pMul(out[j-1],a);return out;}
function inner(a,b){let t=0n;for(const [k,x]of a)t+=x*(b.get(k)||0n)*k.split(",").map(Number).reduce((a,j)=>a*f(j),1n);return t;}
function ok(a,b,which){if(a[0]*b[1]!==a[1]*b[0])throw Error(which+":"+a.join("/")+" vs "+b.join("/"));}
function audit(raw,K=5){
 const B=raw.map(r=>r.map(BigInt)),bt=tr(B),r=B.length,c=B[0].length;
 const L=pow(MM(B,bt),K+1),R=pow(MM(bt,B),K+1),mid=R.map(x=>MM(B,x));
 const d=[q(1)];for(let j=1;j<=K;j++){let x=q(0);for(let l=1;l<=j;l++)x=add(x,mul(q(sum(R[l].map((t,i)=>t[i]))),d[j-l]));d[j]=mul(x,q(1,2*j));}
 const l=pPowers(polys(eye(r),2,r),K,r),v=pPowers(polys(bt,2,r),K,r);
 const v3=polys(bt,3,r),v4=polys(bt,4,r),l3=polys(eye(r),3,r);
 const two3=pMul(v3,v3);let tests=0,negativeOddAt0=null;
 for(let m=0;m<=K;m++){
  ok(q(inner(l[m],v[m]),pairDen(m)**2n),d[m],"pair");tests++;
  if(m>=2){
   const raw4=inner(l[m],pMul(v4,v[m-2])),left=q(raw4,pairDen(m)*4n*pairDen(m-2));
   let target=q(0);for(let a=0;a<=m-2;a++)for(let b=0;b<=m-2-a;b++){
    const z=m-2-a-b,diag=sum(R[a+1].map((row,i)=>row[i]*R[b+1][i][i]));
    target=add(target,mul(d[z],q(3n*diag,4)));
   }ok(left,target,"quartic");if(left[0]<0n)throw Error("quartic sign");tests++;
  }
  if(m>=3){
   const raw33=inner(l[m],pMul(two3,v[m-3])),left=q(raw33,pairDen(m)*18n*pairDen(m-3));let target=q(0);
   for(let a=0;a<=m-3;a++)for(let b=0;b<=m-3-a;b++)for(let c0=0;c0<=m-3-a-b;c0++){
    const z=m-3-a-b-c0;let vv=0n;
    for(let i=0;i<c;i++)for(let j=0;j<c;j++)vv+=9n*R[a+1][i][i]*R[b+1][i][j]*R[c0+1][j][j]+6n*R[a+1][i][j]*R[b+1][i][j]*R[c0+1][i][j];
    target=add(target,mul(d[z],q(vv,18)));
   }ok(left,target,"two cubics");if(left[0]<0n)throw Error("cubic square sign");tests++;
  }
  if(m){
   const k=m-1,left=q(inner(pMul(l3,l[k]),pMul(v3,v[k])),pairDen(k)**2n);let target=q(0);
   for(let a=0;a<=k;a++)for(let b=0;b<=k-a;b++)for(let c0=0;c0<=k-a-b;c0++){
    const z=k-a-b-c0;let cubes=0n,linear=0n;
    for(let i=0;i<r;i++)for(let j=0;j<c;j++){cubes+=mid[a][i][j]*mid[b][i][j]*mid[c0][i][j];linear+=L[a+1][i][i]*mid[b][i][j]*R[c0+1][j][j];}
    target=add(target,mul(d[z],q(6n*cubes)));if(z)target=add(target,mul(d[z-1],q(9n*linear)));
   }ok(left,target,"one cubic on each side");if(m===1&&left[0]<0n)negativeOddAt0=String(left[0]/left[1]);tests++;
  }
 }
 return {crossGram:raw,pairDegreesThrough:K,exactCoefficientChecks:tests,negativeOddAt0};
}
const out=[[[1,-2],[3,1]],[[-2,0],[0,1]],[[0,-1,2],[2,1,0]],[[1,0],[-2,1],[0,2]]].map(x=>audit(x));
console.log(JSON.stringify(out,null,2));
