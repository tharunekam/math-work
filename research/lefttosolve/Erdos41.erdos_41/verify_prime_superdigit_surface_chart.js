'use strict';
const assert=require('node:assert/strict');
function run(){
 const r=5,q=125,b=13,B=b**3;
 function prime(x){for(let i=2;i*i<=x;i++)if(x%i===0)return false;return true}
 let p=3*B+1;while(!prime(p))p++;
 const m=(a,k)=>((a%k)+k)%k;
 const ds=x=>[x%5,Math.floor(x/5)%5,Math.floor(x/25)];
 function mult(x,y){
   const a=ds(x),c=ds(y),z=[0,0,0,0,0];
   for(let i=0;i<3;i++)for(let j=0;j<3;j++)z[i+j]+=a[i]*c[j];
   for(let k=4;k>=3;k--){z[k-2]-=z[k];z[k-3]-=z[k]}
   return m(z[0],5)+5*m(z[1],5)+25*m(z[2],5);
 }
 const matrices=[[[1,2,4],[0,1,3],[0,0,1]],[[1,1,0],[2,0,1],[0,1,3]],[[2,0,1],[1,3,0],[0,1,1]]];
 function encode(t,M){
   const c=ds(t),y=M.map(row=>m(row.reduce((v,a,i)=>v+a*c[i],0),5));
   return y[0]+b*y[1]+b*b*y[2];
 }
 matrices.forEach(M=>assert.equal(new Set(Array.from({length:q},(_,i)=>encode(i,M))).size,q));
 const P=Array.from({length:q},(_,x)=>[x,mult(x,x),mult(x,mult(x,x))].map((z,i)=>encode(z,matrices[i])));
 const row=P.map(([x,y,z])=>x+B*y+B*B*z).sort((a,b)=>a-b);
 const sums=new Set;
 for(let i=0;i<q;i++)for(let j=i;j<q;j++)for(let k=j;k<q;k++){
   const s=row[i]+row[j]+row[k];assert(!sums.has(s));sums.add(s);
 }
 const inv=new Uint16Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
 const top=new Map;for(const [,,z]of P)top.set(z,(top.get(z)||0)+1);
 function degreeRank(d){
   const mons=[];
   for(let i=0;i<=d;i++)for(let j=0;j<=d-i;j++)for(let k=0;k<=d-i-j;k++)mons.push([i,j,k]);
   const basis=Array(mons.length);let rank=0;
   for(const a of P){
     const powers=a.map(x=>{const s=[1];for(let k=1;k<=d;k++)s.push(s[k-1]*x%p);return s});
     const rr=mons.map(([i,j,k])=>powers[0][i]*powers[1][j]%p*powers[2][k]%p);
     for(let j=0;j<mons.length;j++){const v=rr[j];if(!v)continue;
       if(!basis[j]){for(let k=j;k<rr.length;k++)rr[k]=rr[k]*inv[v]%p;basis[j]=rr;rank++;break}
       for(let k=j;k<rr.length;k++)rr[k]=m(rr[k]-v*basis[j][k],p);
     }
   }
   return {d,monomials:mons.length,rank};
 }
 // A plane with noncollinear sites is determined by three of them. Count its actual sites on first encounter.
 const planes=new Set;let maxPlane=2,maxLine=2,collinearTriples=0;
 for(let i=0;i<q;i++)for(let j=i+1;j<q;j++){
   let line=2;const v=P[j].map((x,k)=>m(x-P[i][k],p));
   for(let k=j+1;k<q;k++){
     const w=P[k].map((x,l)=>m(x-P[i][l],p));
     const z=[m(v[1]*w[2]-v[2]*w[1],p),m(v[2]*w[0]-v[0]*w[2],p),m(v[0]*w[1]-v[1]*w[0],p)];
     const ix=z.findIndex(x=>x!==0);
     if(ix<0){line++;collinearTriples++;continue}
     const s=inv[z[ix]];for(let h=0;h<3;h++)z[h]=z[h]*s%p;
     const other=[0,1,2].filter(h=>h!==ix),a=z[other[0]],c=z[other[1]];
     const f=(P[i][0]*z[0]+P[i][1]*z[1]+P[i][2]*z[2])%p;
     const id=((ix*p+a)*p+c)*p+f;
     if(planes.has(id))continue;
     planes.add(id);
     let count=0;
     for(const x of P)if((x[0]*z[0]+x[1]*z[1]+x[2]*z[2])%p===f)count++;
     maxPlane=Math.max(maxPlane,count);
   }
   maxLine=Math.max(maxLine,line);
 }
 maxPlane=Math.max(maxPlane,maxLine);
 return {r,q,base:b,superbase:B,physicalPrime:p,physicalDiameter:row.at(-1)-row[0],sites:q,integerTriples:sums.size,maxTopFibre:Math.max(...top.values()),surfaceEvaluationRanks:Array.from({length:8},(_,i)=>degreeRank(i+1)),planeSpans:planes.size,maxPlane,maxLine,collinearTriples};
}
if(typeof module!=='undefined' && module.exports){module.exports=run;if(require.main===module)console.log(JSON.stringify(run(),null,2));}