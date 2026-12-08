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
function reflectedParents(banks,early=true){
 const {sub,norm,conj,neg,dot,mod}=field7(),all=Array.from({length:48},(_,i)=>i+1),directions=[1,7,16,19],os=Array.from({length:7},()=>[]);
 for(let q of all){let o=[...new Set([q,neg(q),conj(q),neg(conj(q))])].sort((a,b)=>a-b);if(o[0]===q)os[norm(q)].push(o)}
 const rows=[];
 for(const B0 of banks){const B=[0,...B0],K=B.reduce((a,b)=>a+b,0),goal=2*K+2,S=[1,2,3,4,5,6].filter(h=>B[h]>1),U=[1,2,3,4,5,6].filter(h=>B[h]===1),lift=liftSystem(U),dirs=Array(49).fill(0);let templates=0,tests=0,possible=0,example=null;
 const ds=[0,1,7,16,19],compat=Array.from({length:49},(_,u)=>Array.from({length:49},(_,v)=>{const delta=sub(u,v),h=norm(delta);return ds.map((p,i)=>ds.reduce((m,d,j)=>{const a=dot(p,delta),b=dot(d,delta);let gr=new Set([mod(a+b),mod(a-b),mod(-a+b),mod(-a-b)]).size;if(i&&j)gr=Math.max(gr,2);return gr<=B[h]?m|(1<<j):m},0))}));const caps=Array(49).fill(0);function choices(pos){
  if(pos<S.length){const h=S[pos],n=B[h]*(B[h]-1)/2,O=os[h];
   if(B[h]>=4){for(let a of O)for(let v of a)caps[v]=2;choices(pos+1);for(let a of O)for(let v of a)caps[v]=0;return}
   function hist(ix,remain){if(ix===O.length){if(remain===0)choices(pos+1);return}
    for(let t=0;t<=remain;t++){for(let v of O[ix])caps[v]=Math.min(2,t*(4/O[ix].length));hist(ix+1,remain-t)}for(let v of O[ix])caps[v]=0
   }hist(0,n);return
  }
  templates++;const axis=all.filter(v=>v%7===0);
  for(let extra of [0,...axis]){
   const cc=caps.slice();for(let a of axis)cc[a]+=1+Number(a===extra);
   let V=all.filter(v=>cc[v]).sort((u,v)=>cc[u]-cc[v]||u-v),sz=V.map(v=>Math.min(2,cc[v],B[norm(v)])),suf=sz.map((x,i)=>sz.slice(i).reduce((a,b)=>a+b,0));if(2+(suf[0]||0)<goal)continue;
   let chosen=[0],size=[2],angles=[1],sg=lift.add(0);
   const ds=[0,1,7,16,19],idx=V.map(v=>sz[V.indexOf(v)]===2?31:1),init=idx.map((m,i)=>m&compat[0][V[i]][1]);
   function extend(i,m,dom){if(early&&possible)return;tests++;if(m>=goal){possible++;if(!example)example=[chosen.slice(),size.slice(),angles.slice(),extra,caps.slice()];return}
    let pot=m;for(let l=i;l<V.length;l++)pot+=dom[l]?(dom[l]>1?2:1):0;if(pot<goal)return;while(!dom[i])i++;const p=V[i],mask=dom[i];const lmark=lift.add(p);
    if(lmark>=0){for(let d=4;d>=0;d--)if(mask>>d&1){const dm=dom.slice();let rem=m+(d?2:1);for(let l=i+1;l<V.length;l++){dm[l]&=compat[p][V[l]][d];rem+=dm[l]?(dm[l]>1?2:1):0}if(rem<goal)continue;chosen.push(p);size.push(d?2:1);angles.push(ds[d]);extend(i+1,m+(d?2:1),dm);chosen.pop();size.pop();angles.pop();if(early&&possible)break}lift.remove(lmark)}
    extend(i+1,m,dom);
   }
   extend(0,2,init);lift.remove(sg);if(early&&possible)break;
  }
 }
 choices(0);rows.push({B:B0,K,templates,tests,possible,example});
 }return rows
}
const banks=[];for(let a=1;a<=6;a++)for(let b=1;b<=6;b++)for(let c=b+1;c<=6;c++){if(a===b||a===c)continue;const B=Array(7).fill(1);B[a]=3;B[b]=B[c]=2;banks.push(B.slice(1))}for(let a=1;a<=6;a++)for(let b=a+1;b<=6;b++){const B=Array(7).fill(2);B[a]=B[b]=1;banks.push(B.slice(1))}const out=reflectedParents(banks);if(out.length!==75||out.some(x=>x.possible))throw Error('unexpected 10-hue parent');console.log(JSON.stringify(out,null,2));
