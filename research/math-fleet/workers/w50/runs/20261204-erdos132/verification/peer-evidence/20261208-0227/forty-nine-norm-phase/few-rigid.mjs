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
function smallBanks(k,goal){const res=[],seen=new Set(),cmax=[0,2,4,7,9,14,49];
function go(A,left){if(A.length===6){if(left||!A[0]||cmax[A.filter(Boolean).length]<goal)return;let key=A.join(',');if(seen.has(key))return;
 for(let r=1;r<7;r++){let x=[];for(let j=1;j<=6;j++)x[r*j%7-1]=A[j-1];seen.add(x.join(','))}res.push([0,...A]);return}
 for(let a=0;a<=left;a++)go(A.concat(a),left-a)}
go([],k);return res
}
function smallCheck(B,goal,limit=500000){const U=[];for(let j=1;j<7;j++)if(B[j]===1)U.push(j);const base=liftSystem(U),C=base.C,mod=x=>(x%7+7)%7,nn=Array.from({length:49},(_,i)=>Array.from({length:49},(_,j)=>mod((i%7-j%7)**2+(Math.floor(i/7)-Math.floor(j/7))**2)));let nodes=0,tests=0,passed=0,capped=false,witness=null;
function add(v){for(const w of C)if(!B[nn[v][w]])return -1;return base.add(v)}
function test(v){tests++;const a=add(v);if(a<0)return false;base.remove(a);return true}
function rec(P){if(++nodes>limit){capped=true;return true}const c=C.length;if(c>=goal){passed++;const y=localRigid(U,C);if(y.conflict)return false;witness={C:C.slice(),y};return true}if(c+P.length<goal)return false;
 let order=[],bounds=[],b=0,Q=P;while(Q.length){let colour=[],next=[];b++;for(const v of Q){const u=add(v);if(u<0)continue;const good=colour.every(w=>!test(w));base.remove(u);if(good){colour.push(v);order.push(v);bounds.push(b)}else next.push(v)}Q=next}
 for(let i=order.length-1;i>=0;i--){if(c+bounds[i]<goal)return false;let v=order[i],u=add(v);if(u<0)continue;let R=order.slice(0,i).filter(test);if(rec(R))return true;base.remove(u)}return false}
add(0);add(1);rec(Array.from({length:47},(_,i)=>i+2).filter(test));return {B,goal,nodes,tests,passed,capped,witness}
}
const out=[];
for(const [k,goal] of [[3,6],[4,9],[5,10]]){const rows=[];for(const B of smallBanks(k,goal))rows.push(smallCheck(B,goal));out.push(rows);
 if(k>=4 && rows.some(r=>r.capped || r.witness))throw Error('bound failed');
}
console.log(JSON.stringify(out,null,2));