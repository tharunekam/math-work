function enumerateCores(B,goal){const md=x=>(x%7+7)%7,D=Array.from({length:49},(_,i)=>Array.from({length:49},(_,j)=>md((i%7-j%7)**2+(Math.floor(i/7)-Math.floor(j/7))**2))),out=[];let nodes=0;function expand(C,P){nodes++;if(C.length===goal){out.push(C.slice());return}for(let i=0;i<P.length&&C.length+P.length-i>=goal;i++){let v=P[i];expand(C.concat(v),P.slice(i+1).filter(x=>B[D[v][x]]));}}expand([0,1],Array.from({length:47},(_,i)=>i+2).filter(v=>B[D[0][v]]&&B[D[1][v]]));return {out,nodes};}
function liftSystem(U){
 const mod=x=>(x%7+7)%7,inv=[0,1,4,5,2,3,6],row=Array(107).fill(null),log=[],C=[];let bad=false,used=0;let edges=Array.from({length:49},(_,i)=>Array.from({length:49},(_,j)=>{
 const x=i%7-j%7,y=Math.floor(i/7)-Math.floor(j/7),L=x*x+y*y,h=mod(L);return U.includes(h)?[mod(2*x),mod(2*y),h,mod((L-h)/7)]:null
 }));
 function rollback(pos){while(log.length>pos)row[log.pop()]=null}
 function add(v){const prev=log.length,prior={prev,bad,used},m=C.length,p=7+2*m,n=p+2;for(let j=0;j<m;j++){
  const edge=edges[v][C[j]];if(!edge)continue;const [a,b,h,rhs]=edge;used|=1<<h;const q=7+2*j,R=new Uint8Array(n);
  R[0]=rhs;R[h]=6;R[p]=a;R[p+1]=b;R[q]=a?7-a:0;R[q+1]=b?7-b:0;
  let found=false;for(let i=n-1;i>0;i--){const t=R[i];if(!t)continue;const S=row[i];
   if(!S){const k=inv[t];if(k!==1)for(let l=0;l<=i;l++)R[l]=R[l]*k%7;row[i]=R;log.push(i);found=true;break}
   for(let l=0;l<i;l++)R[l]=(R[l]+49-t*S[l])%7;
  }
  if(!found&&R[0])bad=true
 }const colours=used.toString(2).split('1').length-1;if(bad&&log.length===2*(m+1)+colours-4){rollback(prev);bad=prior.bad;used=prior.used;return -1}C.push(v);return prior}
 function remove(prior){C.pop();rollback(prior.prev);bad=prior.bad;used=prior.used}return {add,remove,C}
}
function localRigid(U,C){const S=liftSystem(U);let ops=0,conflict;function rec(start){for(let j=start;j<C.length;j++){ops++;let m=S.add(C[j]);if(m<0){conflict=S.C.concat(C[j]);return true}if(rec(j+1))return true;S.remove(m)}return false}rec(0);return {ops,conflict}}
function certFor(C){const E=[],n=C.length,cols=2*n+7,mod=x=>(x%7+7)%7,I=[0,1,4,5,2,3,6];for(let i=0;i<n;i++)for(let j=0;j<i;j++){const dx=C[i]%7-C[j]%7,dy=Math.floor(C[i]/7)-Math.floor(C[j]/7),ns=dx*dx+dy*dy,h=ns%7,q=(ns-h)/7;let a=Array(cols+1).fill(0);a[2*i]=mod(2*dx);a[2*i+1]=mod(2*dy);a[2*j]=mod(-2*dx);a[2*j+1]=mod(-2*dy);a[2*n+h]=6;a[cols]=q%7;E.push(a)}
let M=[],m=E.length;for(let i=0;i<m;i++){let a=E[i].concat(Array(m).fill(0));a[cols+1+i]=1;let p=cols-1;for(;p>=0;p--){let t=a[p];if(!t)continue;if(!M[p]){let k=I[t];M[p]=a.map(v=>mod(v*k));break}a=a.map((v,j)=>mod(v-t*M[p][j]));}
if(p<0&&a[cols]){let w=a.slice(cols+1).map(v=>mod(v*I[a[cols]]));for(let j=0;j<=cols;j++)if(mod(E.reduce((s,r,i)=>s+r[j]*w[i],0))!==Number(j===cols))throw Error('dual');return w}}
throw Error('not contradictory')}
const rows=[];
for(const H of [[1,4,5,6],[1,3,5,6],[1,3,4,6]]){
 const B=[0,...[1,2,3,4,5,6].map(i=>Number(H.includes(i)))];
 for(const C of enumerateCores(B,9).out){
   const sub=localRigid(H,C).conflict;
   rows.push({H,C,sub,w:certFor(sub)});
 }
}
console.log(JSON.stringify(rows,null,2));