function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}
function nineCores(){
 const F=field7(),{n,sub,mul,norm,conj,inv}=F,all=Array.from({length:n},(_,i)=>i),out=new Map();
 let raw=0;
 function key(C){let best;for(const o of C)for(const b of C){if(o===b)continue;let a=inv(sub(b,o));for(const fl of [false,true]){let R=C.map(z=>mul(sub(z,o),a)).map(z=>fl?conj(z):z).sort((x,y)=>x-y);const k=R.map(x=>String.fromCharCode(65+x)).join('');if(!best||k<best[0])best=[k,R]}}return best}
 for(let mask=1;mask<64;mask+=2){if(mask.toString(2).split('1').length!==5)continue;const adj=(i,j)=>!!(mask&(1<<(norm(sub(i,j))-1)));function rec(C,P){if(C.length===9){raw++;let [k,v]=key(C);out.set(k,v);return}for(let i=0;i<P.length;i++){if(C.length+P.length-i<9)break;let v=P[i];rec(C.concat([v]),P.slice(i+1).filter(w=>adj(v,w)))}}rec([0,1],all.filter(v=>v!==0&&v!==1&&adj(v,0)&&adj(v,1)))}
 return {raw,reps:[...out.values()]}
}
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
function threeSplitWithDouble(){
 const {sub,norm,conj,neg,dot,mod}=field7(),all=Array.from({length:48},(_,i)=>i+1),dirs=[1,7,16,19],os=Array.from({length:7},()=>[]);
 for(let q of all){let o=[...new Set([q,neg(q),conj(q),neg(conj(q))])].sort((a,b)=>a-b);if(o[0]===q)os[norm(q)].push(o)}
 const rows=[];for(let i=1;i<=6;i++)for(let j=i+1;j<=6;j++)for(let l=j+1;l<=6;l++){const S=[i,j,l],b=x=>S.includes(x)?2:1;let templates=0,tests=0,possible=0,linearPassed=0,example=null;const lift=liftSystem([1,2,3,4,5,6].filter(x=>!S.includes(x)));
 for(let a of os[i])for(let c of os[j])for(let e of os[l]){templates++;let cap=Array(49).fill(0);for(let O of [a,c,e])for(const v of O)cap[v]=4/O.length;
 const axis=all.filter(v=>v%7===0);for(let exceptional of [0,...axis]){const caps=cap.slice();for(const v of axis)caps[v]+=1+Number(v===exceptional);
 const V=[0],sizes=[2],axes=[1],digits=all.filter(v=>caps[v]>0),remaining=digits.map(v=>Math.min(2,caps[v],b(norm(v))));
 const suff=remaining.map((x,ii)=>remaining.slice(ii).reduce((x,y)=>x+y,0));function rec(ii,m){
 tests++;if(m>=20){possible++;const marks=[];let pass=true;for(const pp of V){const z=lift.add(pp);if(z<0){pass=false;break}marks.push(z)}while(marks.length)lift.remove(marks.pop());if(pass)linearPassed++;if(pass&&!example)example=[V.slice(),sizes.slice(),axes.slice(),[a,c,e],exceptional];return}
 if(ii===digits.length||m+suff[ii]<20)return;const v=digits[ii];
 for(let si=remaining[ii];si>=0;si--){if(si===0){rec(ii+1,m);continue}for(const u of si===1?[0]:dirs){let ok=true;
  for(let jj=0;jj<V.length;jj++){const delta=sub(v,V[jj]),h=norm(delta),p=dot(u,delta),q=dot(axes[jj],delta);let need=new Set([mod(p+q),mod(p-q),mod(-p+q),mod(-p-q)]).size;if(si===2&&sizes[jj]===2)need=Math.max(2,need);if(need>b(h)){ok=false;break}}
  if(ok){V.push(v);sizes.push(si);axes.push(u);rec(ii+1,m+si);V.pop();sizes.pop();axes.pop()}
 }}}
 rec(0,2)
 }}
 rows.push({split:S,templates,tests,possible,linearPassed,example});
 }return rows;
}
const report=threeSplitWithDouble();if(report.some(r=>r.linearPassed))throw Error('lift survived');console.log(JSON.stringify(report,null,2));
