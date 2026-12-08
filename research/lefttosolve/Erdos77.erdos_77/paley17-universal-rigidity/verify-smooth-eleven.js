'use strict';
const assert=require('node:assert/strict');
function gramRows(d,p,s,t,seed){
const V=Array.from({length:17},(_,i)=>i),R=new Set([1,2,4,8,9,13,15,16]),mod=x=>(x%p+p)%p;
const adj=(i,j)=>R.has((j-i+17)%17)?1:0,M=V.map(i=>V.map(j=>mod(17*(adj(i,j)+(i===j?d:0))-8-d)));
const outside=V.filter(i=>i!==s&&i!==t);
const det3=(a,b,c,x,y,z)=>mod(M[a][x]*(M[b][y]*M[c][z]-M[b][z]*M[c][y])-M[a][y]*(M[b][x]*M[c][z]-M[b][z]*M[c][x])+M[a][z]*(M[b][x]*M[c][y]-M[b][y]*M[c][x]));
let rand=seed>>>0, next=()=>{rand=(Math.imul(rand,1664525)+1013904223)>>>0;return rand},perm=a=>{for(let i=a.length-1;i&&seed;i--){let j=next()%(i+1);[a[i],a[j]]=[a[j],a[i]];}return a};let anchors=perm(V.flatMap(a=>V.filter(b=>b>a).map(b=>[a,b])));let u=0,v=0;
for(const [a,b]of anchors)if(mod(M[s][a]*M[t][b]-M[s][b]*M[t][a])){u=a;v=b;break}
let K=outside.map(i=>V.map(j=>det3(s,t,i,u,v,j)));const cs=[];for(let a=0;a<17;a++)for(let b=a;b<17;b++)cs.push([a,b]);perm(cs);const ar=K.map(row=>cs.map(([a,b])=>mod(row[a]*row[b])));let cols=[],h=0;
for(let j=0;j<cs.length&&h<ar.length;j++){let k=h;while(k<ar.length&&!ar[k][j])k++;if(k===ar.length)continue;[ar[h],ar[k]]=[ar[k],ar[h]];let piv=ar[h][j],inv=1;while(inv*piv%p!==1)inv++;for(let i=h+1;i<ar.length;i++){let z=mod(ar[i][j]*inv);for(let c=j;c<cs.length;c++)ar[i][c]=mod(ar[i][c]-z*ar[h][c])}cols.push(cs[j]);h++}return {rank:h,u,v,cols};}
function integral(s,t,sel){
 const V=Array.from({length:17},(_,i)=>i),Q=new Set([1,2,4,8,9,13,15,16]);
 const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]],minus=(x,y)=>[x[0]-y[0],x[1]-y[1]], times=(x,y)=>[x[0]*y[0]+4n*x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1]];
 const zero=x=>!x[0]&&!x[1],norm=x=>x[0]**2n+x[0]*x[1]-4n*x[1]**2n;
 const divide=(x,y)=>{let d=norm(y),z=times(x,[y[0]+y[1],-y[1]]);if(z[0]%d||z[1]%d)throw Error('nonintegral division');return [z[0]/d,z[1]/d]};
 const M=V.map(i=>V.map(j=>[BigInt(17*Number(Q.has((j-i+17)%17))-8),BigInt(17*Number(i===j)-1)]));
 const minor=(i,j)=>{let c=[sel.u,sel.v,j],r=[s,t,i],d=[0n,0n];for(const [a,b,k,h]of[[0,1,2,1],[0,2,1,-1],[1,0,2,-1],[1,2,0,1],[2,0,1,1],[2,1,0,-1]]){let v=times(M[r[0]][c[a]],times(M[r[1]][c[b]],M[r[2]][c[k]]));d=h>0?plus(d,v):minus(d,v)}return d};
 const A=V.filter(i=>i!==s&&i!==t).map(i=>{let row=V.map(j=>minor(i,j));return sel.cols.map(([a,b])=>times(row[a],row[b]))});let prev=[1n,0n],sign=1n;for(let k=0;k<14;k++){let j=k;while(j<15&&zero(A[j][k]))j++;if(j===15)return [0n,0n,0n];if(j!==k){[A[j],A[k]]=[A[k],A[j]];sign=-sign}const pivot=A[k][k];for(let i=k+1;i<15;i++)for(let j=k+1;j<15;j++)A[i][j]=divide(minus(times(A[i][j],pivot),times(A[i][k],A[k][j])),prev);prev=pivot;}let z=A[14][14].map(x=>sign*x);return [z[0],z[1],norm(z)];
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
const results=[];
for(const t of [1,3]){
 let g=0n,proof=[];
 for(let i=0;i<50;i++){
  const seed=i*13279,sel=gramRows(29,101,0,t,seed);
  assert.equal(sel.rank,15);
  const [a,b,n]=integral(0,t,sel);
  const h=gcd(g,n);
  if(h!==g){g=h;proof.push({seed,u:sel.u,v:sel.v,columns:sel.cols,determinant:[String(a),String(b)],norm:String(n),gcd:String(g)});}
  let z=g;for(const p of [2n,17n])while(z%p===0n)z/=p;
  if(z===1n)break;
 }
 if(g%2n===0n){
  const seed=5478,sel=gramRows(0,2,0,t,seed);
  assert.equal(sel.rank,15);
  const [a,b,n]=integral(0,t,sel);
  assert.notEqual(n%2n,0n);
  g=gcd(g,n);
  proof.push({seed,searchPrime:2,searchMu:0,u:sel.u,v:sel.v,columns:sel.cols,determinant:[String(a),String(b)],norm:String(n),gcd:String(g)});
 }
 let z=g,two=0,seventeen=0;while(z%2n===0n){two++;z/=2n;}while(z%17n===0n){seventeen++;z/=17n;}
 assert.equal(z,1n);assert.equal(two,0);assert.equal(seventeen,154);
 results.push({sites:[0,t],gcd:String(g),two,seventeen,proof});
}
console.log(JSON.stringify({ring:'Z[mu]/(mu^2-mu-4)',kernelDimension:6,outsideSites:15,results},null,2));
