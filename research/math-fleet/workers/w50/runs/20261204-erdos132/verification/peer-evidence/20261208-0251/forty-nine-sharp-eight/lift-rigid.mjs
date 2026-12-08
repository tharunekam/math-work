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
function extendLift(U,root,goal,limit){
const s=liftSystem(U);let nodes=0,tests=0,witness=null,capped=false,max=0,grads={};
for(const r of root)if(s.add(r)<0)return {rootInvalid:true};
function test(v){tests++;const u=s.add(v);if(u<0)return false;s.remove(u);return true}
function rec(P){if(++nodes>limit){capped=true;return true}let c=s.C.length;grads[c]=1+(grads[c]||0);max=Math.max(max,c);if(c>=goal){witness=s.C.slice();return true}if(c+P.length<goal)return false;
 let order=[],bounds=[],b=0,Q=P;
 while(Q.length){let colour=[],next=[];b++;for(const v of Q){let same=true;if(c>=4&&colour.length){let u=s.add(v);for(const w of colour)if(test(w)){same=false;break}s.remove(u)}else same=!colour.length;
   if(same){colour.push(v);order.push(v);bounds.push(b)}else next.push(v)}Q=next}
 for(let i=order.length-1;i>=0;i--){if(c+bounds[i]<goal)return false;const v=order[i],u=s.add(v);if(u<0)throw Error('unfiltered');
 const P2=order.slice(0,i).filter(test);if(rec(P2))return true;s.remove(u)}
 return false
}
rec(Array.from({length:49},(_,i)=>i).filter(i=>!root.includes(i)&&test(i)));
return {nodes,tests,max,grads,capped,witness}
}
const U=process.argv[2].split('').map(Number),goal=Number(process.argv[3]);const r=extendLift(U,[0,1],goal,1e8);console.log(JSON.stringify({U,goal,...r},null,2));if(r.capped)process.exitCode=2;
