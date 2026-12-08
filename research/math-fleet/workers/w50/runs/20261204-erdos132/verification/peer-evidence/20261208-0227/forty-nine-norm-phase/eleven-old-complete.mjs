function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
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
function twoHeight(C,bank,opts={}){
 const n=C.length,offset=2*n,dim=offset+13,rows=Array(dim),inv=[0,1,4,5,2,3,6];const md=x=>(x%7+7)%7;
 const signed=x=>x>3?x-7:x;const X=C.map(x=>signed(x%7)),Y=C.map(x=>signed(Math.floor(x/7))),norm=(x,y)=>md(x*x+y*y);
 let conflicts=0,nodes=0,cap=false;const log=[],W=[],prior=Array(7).fill(null);
 function reduce(r){for(let i=dim-1;i>=0;i--){let a=r[i];if(a){const s=rows[i];if(!s)continue;for(let j=0;j<=dim;j++)if(s[j])r[j]=md(r[j]-a*s[j])}}
   let lead=dim-1;while(lead>=0&&!r[lead])lead--;return lead}
 function insert(v){const r=v.slice(),p=reduce(r);if(p<0)return !r[dim];const k=inv[r[p]];for(let j=0;j<=dim;j++)r[j]=md(r[j]*k);rows[p]=r;log.push(p);return true}
 function roll(i){while(log.length>i)rows[log.pop()]=null}
 function eq(list,c=0){const v=new Uint8Array(dim+1);for(let [i,a]of list)v[i]=md(v[i]+a);v[dim]=md(c);return v}
 const fixed=opts.old===true,H=Array(7).fill(null);
 if(fixed){for(let i=1;i<n;i++){const h=norm(X[i],Y[i]);if(X[i]&&bank[h]===2){if(H[h]===null)H[h]=i;}}}
 function finish(truth){return {ok:truth,nodes,conflicts,capped:cap,rank:log.length}}
 if(!insert(eq([[0,1]]))||!insert(eq([[1,1]])))throw Error('origin');
 if(!fixed){if(!insert(eq([[2,1]]))||!insert(eq([[3,1]])))throw Error('chart')}
 const lvar=offset+12;
 if(fixed)for(let i=1;i<n;i++){
  const h=norm(X[i],Y[i]),q=H[h];if(X[i]&&q!==null&&q!==i){if(!insert(eq([[2*i,1],[2*q,X[i]===X[q]?-1:1]])))return finish(false);
   if(Y[i]&&Y[q])if(!insert(eq([[2*i+1,1],[2*q+1,Y[i]===Y[q]?-1:1]])))return finish(false)}
  if(!X[i]&&(bank[h]===1||!opts.caps?.[C[i]]))if(!insert(eq([[2*i,1]])))return finish(false)
 }
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const dx=X[i]-X[j],dy=Y[i]-Y[j],h=norm(dx,dy),q=(dx*dx+dy*dy-h)/7,c=offset+2*(h-1),g=[[2*i,2*dx],[2*j,-2*dx],[2*i+1,2*dy],[2*j+1,-2*dy]];
  const add=(a,b=0)=>eq(g.concat([[a,-1],[lvar,b]]),q);
  if(fixed&&j===0&&X[i]&&H[h]!==null){if(!insert(add(c)))return finish(false);continue}
  if(fixed&&j===0&&X[i]===0&&opts.caps?.[C[i]]&&bank[h]>1)continue;
  if(bank[h]===1){if(!insert(add(c)))return finish(false);continue}
  if(H[h]!==null){const v=X[H[h]];W.push([add(c,v),add(c,-v)]);continue}
  if(prior[h]===null){prior[h]=i*n+j;if(!insert(add(c)))return finish(false)}
  else W.push([add(c),add(c+1)])
 }
 function dfs(P){if(++nodes>(opts.limit??50000)){cap=true;return true}const ck=log.length;let Q=P;
  for(;;){let other=[],picked=null,best=-1;let changed=false;for(const [a,b]of Q){
    const ca=a.slice(),cb=b.slice(),pa=reduce(ca),pb=reduce(cb);
    if((pa<0&&!ca[dim])||(pb<0&&!cb[dim]))continue;
    if(pa<0&&pb<0){conflicts++;roll(ck);return false}
    if(pa<0||pb<0){if(!insert(pa<0?b:a))throw Error('linear propagate');changed=true;continue}
    let score=0;for(let j=0;j<dim;j++)if(ca[j]||cb[j])score--;
    other.push([a,b]);if(picked===null||score>best){best=score;picked=[a,b]}
   }
   if(!other.length){roll(ck);return true}if(changed){Q=other;continue}
   const k=log.length;for(const v of picked){if(!insert(v))continue;if(dfs(other)){roll(ck);return true}roll(k)}roll(ck);return false
  }
 }
 return finish(dfs(W));
}
function banks(K,lo=3){const ans=[],seen=new Set;function rec(a,left){if(a.length===6){if(left||a.filter(x=>x>=2).length<lo)return;const k=a.join('');if(seen.has(k))return;for(let r of [1,2,4]){const b=[];for(let h=1;h<=6;h++)b[r*h%7-1]=a[h-1];seen.add(b.join(''))}ans.push(a);return}for(let v=1;v<=Math.min(7,left-5+a.length);v++)rec(a.concat(v),left-v)}rec([],K);return ans}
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
function reflectedPairLifts(banks,early=true){
 const {sub,norm,conj,neg,dot,mod}=field7(),all=Array.from({length:48},(_,i)=>i+1),directions=[1,7,16,19],os=Array.from({length:7},()=>[]);
 for(let q of all){let o=[...new Set([q,neg(q),conj(q),neg(conj(q))])].sort((a,b)=>a-b);if(o[0]===q)os[norm(q)].push(o)}
 const rows=[];
 for(const B0 of banks){const B=[0,...B0],K=B.reduce((a,b)=>a+b,0),goal=2*K+2,S=[1,2,3,4,5,6].filter(h=>B[h]>1),U=[1,2,3,4,5,6].filter(h=>B[h]===1),lift=liftSystem(U),dirs=Array(49).fill(0);let templates=0,tests=0,possible=0,example=null;const memo=new Map();let checked=0,lnodes=0,failed=0,capped=0;
function physicalCheck(C){const S=C.slice().sort((a,b)=>a-b),key=S.map(q=>''+q+':'+(q%7===0&&caps[q]?1:0)).join(',');if(memo.has(key))return memo.get(key);
 const result=twoHeight([0,...S.filter(q=>q!==0)],B,{old:true,caps,limit:3000});checked++;lnodes+=result.nodes;if(result.capped)capped++;if(!result.ok)failed++;memo.set(key,result.ok);return result.ok;}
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
   function extend(i,m,dom){if(early&&possible)return;tests++;if(m>=goal){if(!physicalCheck(chosen))return;possible++;if(!example)example=[chosen.slice(),size.slice(),angles.slice(),extra,caps.slice()];return}
    let pot=m;for(let l=i;l<V.length;l++)pot+=dom[l]?(dom[l]>1?2:1):0;if(pot<goal)return;while(!dom[i])i++;const p=V[i],mask=dom[i];const lmark=lift.add(p);
    if(lmark>=0){for(let d=4;d>=0;d--)if(mask>>d&1){const dm=dom.slice();let rem=m+(d?2:1);for(let l=i+1;l<V.length;l++){dm[l]&=compat[p][V[l]][d];rem+=dm[l]?(dm[l]>1?2:1):0}if(rem<goal)continue;chosen.push(p);size.push(d?2:1);angles.push(ds[d]);extend(i+1,m+(d?2:1),dm);chosen.pop();size.pop();angles.pop();if(early&&possible)break}lift.remove(lmark)}
    extend(i+1,m,dom);
   }
   extend(0,2,init);lift.remove(sg);if(early&&possible)break;
  }
 }
 choices(0);rows.push({B:B0,K,templates,tests,possible,checked,failed,capped,lnodes,example});
 }return rows
}
const rest=banks(11).filter(B=>B.filter(z=>z>1).length<=4);
const ordinary=reflectedParents(rest,true);
const pair=reflectedPairLifts([[1,2,2,2,2,2],[2,2,1,2,2,2]],true);
if(ordinary.some(x=>x.possible)||pair.some(x=>x.possible||x.capped))throw Error('survived');
console.log(JSON.stringify({ordinary,pair},null,2));
