function liftSystem(U){
 const mod=x=>(x%7+7)%7,inv=[0,1,4,5,2,3,6],row=Array(107).fill(null),log=[],C=[];let edges=Array.from({length:49},(_,i)=>Array.from({length:49},(_,j)=>{
 const x=i%7-j%7,y=Math.floor(i/7)-Math.floor(j/7),L=x*x+y*y,h=mod(L);return U.includes(h)?[mod(2*x),mod(2*y),h,mod((L-h)/7)]:null
 }));
 function rollback(pos){while(log.length>pos)row[log.pop()]=null}
 function add(v){const prev=log.length,m=C.length,p=7+2*m,n=p+2;for(let j=0;j<m;j++){
  const edge=edges[v][C[j]];if(!edge)continue;const [a,b,h,rhs]=edge,q=7+2*j,R=new Uint8Array(n);
  R[0]=rhs;R[h]=6;R[p]=a;R[p+1]=b;R[q]=a?7-a:0;R[q+1]=b?7-b:0;
  let found=false;for(let i=n-1;i>0;i--){const t=R[i];if(!t)continue;const S=row[i];
   if(!S){const k=inv[t];if(k!==1)for(let l=0;l<=i;l++)R[l]=R[l]*k%7;row[i]=R;log.push(i);found=true;break}
   for(let l=0;l<i;l++)R[l]=(R[l]+49-t*S[l])%7;
  }
  if(!found&&R[0]){rollback(prev);return -1}
 }C.push(v);return prev}
 function remove(pos){C.pop();rollback(pos)}return {add,remove,C}
}
function enumerateHeights(U,C,B,budget=100000){const n=C.length,A=2*n+U.length,M=A,rows=Array(A).fill(null),mod=x=>(x%7+7)%7,inv=[0,1,4,5,2,3,6];let rank=0,invalid=false;
 function put(R){for(let i=A-1;i>=0;i--){const t=R[i];if(!t)continue;const Q=rows[i];if(!Q){const z=inv[t];for(let j=0;j<=i;j++)R[j]=R[j]*z%7;R[M]=R[M]*z%7;rows[i]=R;rank++;return}for(let j=0;j<i;j++)R[j]=(R[j]+49-t*Q[j])%7;R[M]=(R[M]+49-t*Q[M])%7}if(R[M])invalid=true}
 for(let j=0;j<4;j++){let R=new Uint8Array(A+1);R[j]=1;put(R)}
 const tests=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=C[i]%7-C[j]%7,y=Math.floor(C[i]/7)-Math.floor(C[j]/7),h=mod(x*x+y*y),ix=U.indexOf(h),q=(x*x+y*y-h)/7,p=mod(2*x),t=mod(2*y);tests.push([i,j,h,p,t,mod(q)]);
 if(ix<0)continue;let R=new Uint8Array(A+1);R[2*i]=p;R[2*i+1]=t;R[2*j]=mod(-p);R[2*j+1]=mod(-t);R[2*n+ix]=6;R[M]=mod(q);put(R);if(invalid)return {no:true,linear:true,rank}
 }
 const dim=A-rank;if(7**dim>budget)return {no:false,skipped:dim};
 const X=new Uint8Array(A),pop=Array.from({length:128},(_,k)=>k.toString(2).split('1').length-1),free=[];for(let j=0;j<A;j++)if(!rows[j])free.push(j);
 for(let code=0;code<7**dim;code++){let b=code;for(const f of free){X[f]=b%7;b=Math.floor(b/7)}for(let i=0;i<A;i++){const row=rows[i];if(!row)continue;let t=row[M];for(let j=0;j<i;j++)t+=X[j]*row[j];X[i]=mod(-t)}
  const h=Array(7).fill(0);let good=true;for(let [i,j,d,p,t,q]of tests){const x=mod(q+p*(X[2*i]-X[2*j])+t*(X[2*i+1]-X[2*j+1]));h[d]|=1<<x;if(pop[h[d]]>B[d]){good=false;break}}
  if(good)return {no:false,dim,X:[...X],heights:h.map(y=>Array.from({length:7},(_,i)=>i).filter(t=>y>>t&1))};
 }return {no:true,dim,rank}
}
function smallBanks(k,goal){const res=[],seen=new Set(),cmax=[0,2,4,7,9,14,49];
function go(A,left){if(A.length===6){if(left||!A[0]||cmax[A.filter(Boolean).length]<goal)return;let key=A.join(',');if(seen.has(key))return;
 for(let r=1;r<7;r++){let x=[];for(let j=1;j<=6;j++)x[r*j%7-1]=A[j-1];seen.add(x.join(','))}res.push([0,...A]);return}
 for(let a=0;a<=left;a++)go(A.concat(a),left-a)}
go([],k);return res
}
function smallCheck(B,goal,limit=500000){const U=[];for(let j=1;j<7;j++)if(B[j]===1)U.push(j);const base=liftSystem(U),C=base.C,mod=x=>(x%7+7)%7,nn=Array.from({length:49},(_,i)=>Array.from({length:49},(_,j)=>mod((i%7-j%7)**2+(Math.floor(i/7)-Math.floor(j/7))**2)));let nodes=0,tests=0,passed=0,capped=false,witness=null;
function add(v){for(const w of C)if(!B[nn[v][w]])return -1;return base.add(v)}
function test(v){tests++;const a=add(v);if(a<0)return false;base.remove(a);return true}
function rec(P){if(++nodes>limit){capped=true;return true}const c=C.length;if(c>=goal){passed++;const y=enumerateHeights(U,C,B);if(y.no)return false;witness={C:C.slice(),y};return true}if(c+P.length<goal)return false;
 let order=[],bounds=[],b=0,Q=P;while(Q.length){let colour=[],next=[];b++;for(const v of Q){const u=add(v);if(u<0)continue;const good=colour.every(w=>!test(w));base.remove(u);if(good){colour.push(v);order.push(v);bounds.push(b)}else next.push(v)}Q=next}
 for(let i=order.length-1;i>=0;i--){if(c+bounds[i]<goal)return false;let v=order[i],u=add(v);if(u<0)continue;let R=order.slice(0,i).filter(test);if(rec(R))return true;base.remove(u)}return false}
add(0);add(1);rec(Array.from({length:47},(_,i)=>i+2).filter(test));return {B,goal,nodes,tests,passed,capped,witness}
}
const limits = [[3,6],[4,9],[5,10],[6,10],[7,13]];
const claims=[];
for (const [k,goal] of limits) for (const B of smallBanks(k,goal)) {
  const row=smallCheck(B,goal);
  if (row.witness || row.capped) throw Error(JSON.stringify(row));
  claims.push(row);
}
console.log(JSON.stringify(claims,null,2));
