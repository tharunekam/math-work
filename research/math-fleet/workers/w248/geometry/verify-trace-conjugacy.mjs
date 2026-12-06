import { determinantWalk } from './verify-determinant-capacity.mjs';
import fs from 'node:fs';
import assert from 'node:assert/strict';

function traceWalk(n){
 const mod=x=>(x%n+n)%n;
 function eg(a,b){if(!b)return[a,1,0];const [g,x,y]=eg(b,a%b);return [g,y,x-Math.floor(a/b)*y]}
 const ranks=new Int32Array(n*n).fill(-1), cols=[];
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const[g,x,y]=eg(a,c),[d,s]=eg(g,n);if(d!==1)continue;ranks[a*n+c]=cols.length;cols.push([a,c,mod(x*s),mod(y*s)])}
 const size=cols.length*n, rot=new Uint32Array(size), ir=new Uint32Array(size),J=new Int32Array(cols.length);
 for(let i=0;i<cols.length;i++){const[a,c,u,v]=cols[i];J[i]=ranks[mod(-c)*n+a];for(let k=0;k<n;k++){const b=mod(k*a-v),d=mod(k*c+u),j=ranks[b*n+d],[,,w,z]=cols[j],t=j*n+mod(-w*a-z*c);rot[i*n+k]=t;ir[t]=i*n+k}}
 const d=new Uint8Array(size),Q=new Uint32Array(size),id=ranks[n]*n;Q[0]=id;d[id]=1;let len=1,D=0;for(let i=0;i<len;i++){const g=Q[i],k=g%n,h=d[g]+1;for(const z of [k===0?g+n-1:g-1,k===n-1?g-n+1:g+1,rot[g],ir[g]])if(!d[z]){d[z]=h;Q[len++]=z;D=Math.max(D,h-1)}}if(len!==size)throw Error("reach "+n);
 const hist=new Uint32Array(D+1),grid=new Uint32Array((D+1)*cols.length),second=new Uint32Array((D+1)*cols.length);for(let i=0;i<size;i++){const h=d[i]-1;hist[h]++;grid[h*cols.length+Math.floor(i/n)]++;second[h*cols.length+Math.floor(rot[i]/n)]++}

 const width=n*n, stride=(D+1)*width;
 const byTC=new Uint32Array(stride),byTY=new Uint32Array(stride),central=new Uint8Array(width).fill(0);
 for(let i=0;i<size;i++){
   const [a,c]=cols[Math.floor(i/n)], [b,z]=cols[Math.floor(rot[i]/n)], h=d[i]-1,t=mod(a+z),y=mod(b-c);
   byTC[h*width+t*n+c]++; byTY[h*width+t*n+y]++;
   if(a===z && !mod(b+c))central[t*n+y]=1;
 }
 const ord=Array.from({length:n},(_,c)=>n/eg(c,n)[0]);
 const C=Array.from({length:2},()=>new Uint32Array(width)),Y=Array.from({length:2},()=>new Uint32Array(width)),E=Array.from({length:2},()=>new Uint32Array(width)),F=Array.from({length:2},()=>new Uint32Array(width));
 for(let h=0;h<=D;h++)for(let j=0;j<width;j++){E[h%2][j]+=byTC[h*width+j];F[h%2][j]+=byTY[h*width+j];}
 function bound(C,Y,p,sharpen){
   const val=(B,k,z)=>k<0?B[0][z]+B[1][z]:B[k][z];
   let total=0;
   for(let t=0;t<n;t++){
     let cBound=0,yBound=0;
     for(let c=0;c<n;c++) {
       const target=t*n+c,source1=mod(t-c)*n+c,source2=mod(t+c)*n+c,pout=p<0?-1:1-p;
       const T=m=>m+Number(sharpen && m%ord[c]!==0);
       const r=Math.max(T(val(C,p,source1)),T(val(C,p,source2)));
       cBound+=Math.max(0,r-val(C,pout,target));
       const rot1=mod(-c)*n+t,rot2=c*n+mod(-t);
       const S=j=>{const m=val(Y,p,j);return m+Number(sharpen && !central[j] && m%2!==0);};
       yBound+=Math.max(0,S(rot1)-val(Y,pout,target),S(rot2)-val(Y,pout,target));
     }
     total+=Math.max(cBound,yBound);
   }
   return total;
 }
 const prefix=[],tail=[],weakPrefix=[],weakTail=[];
 for(let h=0;h<=D;h++){
  if(h>0){tail[h]=Math.max(bound(E,F,-1,true),n%2===0?bound(E,F,h%2,true):0);weakTail[h]=Math.max(bound(E,F,-1,false),n%2===0?bound(E,F,h%2,false):0);}
  for(let j=0;j<width;j++){const k=byTC[h*width+j],v=byTY[h*width+j];C[h%2][j]+=k;E[h%2][j]-=k;Y[h%2][j]+=v;F[h%2][j]-=v;}
  if(h<D){prefix[h]=Math.max(bound(C,Y,-1,true),n%2===0?bound(C,Y,h%2,true):0);weakPrefix[h]=Math.max(bound(C,Y,-1,false),n%2===0?bound(C,Y,h%2,false):0);}
 }
 return {n,D,peak:hist.indexOf(Math.max(...hist)),spheres:[...hist],prefix,tail,weakPrefix,weakTail};
}

function traceReport(rows,base){
 let eligible=0,eligibleSharp=0,eligiblePlain=0,better=0,improvement=0;
 let prefixCertificates=0,tailCertificates=0,terminalCertificates=0;
 let strongerBallBounds=0,strongerTailBounds=0;
 const additions=[];
 for(const r of rows){
  const reference=base[r.n-3]; assert.deepEqual(r.spheres,reference.spheres);
  for(let h=0;h<=r.D;h++)for(const side of ["prefix","tail"]){
   const next=side==="prefix"?h+1:h-1;if(next<0||next>r.D)continue;
   const bound=r[side][h], plain=r[side==="prefix"?"weakPrefix":"weakTail"][h];
   assert.ok(plain<=bound&&bound<=r.spheres[next]);
   if(bound>plain){better++;improvement+=bound-plain;}
   const previous=Math.max(reference[side+"_external"][h]??0,reference[side+"_parity"][h]??0);
   if(bound>previous){if(side==="prefix")strongerBallBounds++;else strongerTailBounds++;}
   if(side==="prefix"?h>=r.peak:h<=r.peak)continue;
   eligible++;
   if(bound>=r.spheres[h]){
    eligibleSharp++;
    if(side==="prefix")prefixCertificates++;else tailCertificates++;
    if(previous<r.spheres[h])additions.push({n:r.n,radius:h,side,previous,bound,current:r.spheres[h],adjacent:r.spheres[next]});
   }
   if(plain>=r.spheres[h])eligiblePlain++;
  }
  if(r.tail[r.D]>=r.spheres[r.D])terminalCertificates++;
 }
 return {levels:rows.length,eligible,eligibleSharp,eligiblePlain,better,improvement,
   prefixCertificates,tailCertificates,terminalCertificates,strongerBallBounds,strongerTailBounds,additions};
}
const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url),"utf8"));
const base=read("two-column-profile-results.json").rows;
const upper=Number(process.argv[2]??99);
assert.ok(Number.isInteger(upper)&&upper>=3&&upper<=99);
const rows=base.filter(row=>row.n<=upper).map(row=>traceWalk(row.n));
const previous=base.slice(0,rows.length).map(row=>determinantWalk(row.n));
const report=traceReport(rows,previous);
if(upper===99)assert.deepEqual(report,read("trace-conjugacy-results.json"));
console.log(JSON.stringify(report,null,2));
