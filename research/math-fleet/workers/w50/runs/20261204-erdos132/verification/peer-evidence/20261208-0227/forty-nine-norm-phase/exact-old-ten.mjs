function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function liftSystem(){let C=[];return {C,add(v){let n=C.length;C.push(v);return n},remove(n){if(C.length!==n+1)throw Error('rollback');C.pop()}}}
function clauseXL(P,initial,cap=3){
 const m=x=>(x%7+7)%7,inv=[0,1,4,5,2,3,6],D=P[0][0].length-1,free=Array.from({length:D},(_,i)=>i).filter(i=>!initial[i]),dim=free.length;
 if(dim>54)return {bad:false,dim};let polis=[];
 function linear(t){let l=[];if(t[D])l.push([[],t[D]]);for(let f=0;f<dim;f++)if(t[free[f]])l.push([[f],t[free[f]]]);return l}
 for(const [a,b] of P){const A=linear(a),B=linear(b),s=new Map();for(let [pq,w]of A)for(let [qr,v]of B){const key=pq.concat(qr).sort((x,y)=>x-y).join(',');s.set(key,m((s.get(key)||0)+w*v))}const T=[...s].filter(x=>x[1]).map(([k,w])=>[k?k.split(',').map(Number):[],w]);if(T.length)polis.push(T)}
 const stats=[];
 for(let deg=2;deg<=cap;deg++){const ids=new Map([['',0]]),base=[],bs=[...Array(dim)].map((_,k)=>[k]),multipliers=[[]];if(deg>=3)multipliers.push(...bs);if(deg>=4)for(let i=0;i<dim;i++)for(let j=i;j<dim;j++)multipliers.push([i,j]);
 const rows=new Map();let rank=0,ops=0;const seen=new Set();
 for(const mono of multipliers)for(const pp of polis){
   let s=new Map();for(let [msg,c] of pp){const k=msg.concat(mono).sort((a,b)=>a-b).join(',');if(!ids.has(k))ids.set(k,ids.size);s.set(ids.get(k),c)}
   for(;;){let j=-1;for(const k of s.keys())if(k>j)j=k;if(j<0)break;if(j===0)return {bad:true,deg,dim,rank,ops};
     const a=s.get(j),row=rows.get(j);if(!row){const iv=inv[a];for(const [k,v] of s)s.set(k,m(iv*v));rows.set(j,s);rank++;break}
     ops+=row.size;for(const [k,v]of row){const t=m((s.get(k)||0)-a*v);if(t)s.set(k,t);else s.delete(k)}
   }
 }
 stats.push({deg,rank,ops,mons:ids.size})
 }
 return {bad:false,dim,stats}
}
function quadLift(C,B,caps,limit=3000){
 const F=field7(),m=x=>(x%7+7)%7,bal=x=>x>3?x-7:x,sg=x=>x<0?-1:1;
 const ids=new Map(),res=[0],x=[],y=[],h0=Array(7).fill(-1),ds=[0,1,4,5,2,3,6],fvars=[],atres=[];
 function variable(key,val){if(!ids.has(key)){ids.set(key,res.length);res.push(m(val))}return ids.get(key)}
 const a=variable('pin',0);x[0]=a;y[0]=0;
 for(let i=1;i<C.length;i++){const u=bal(C[i]%7),v=bal(Math.floor(C[i]/7)),h=F.norm(C[i]);
  if(B[h]===2&&u){x[i]=sg(u)*variable('xh'+h,Math.abs(u));y[i]=v?sg(v)*variable('yh'+h,Math.abs(v)):variable('y'+i,0);if(h0[h]<0)h0[h]=i}
  else{x[i]=u?variable('x'+i,u):(!caps[C[i]]||B[h]===1?0:variable('x'+i,0));y[i]=B[h]===1?sg(v)*variable('ys'+h,Math.abs(v)):variable('y'+i,v)}
 }
 const mid=new Map(),rv=[];function mono(i,j){
  if(!i||!j)return [0,0];let u=Math.abs(i),v=Math.abs(j);if(u>v)[u,v]=[v,u];const key=u*256+v;
  if(!mid.has(key)){mid.set(key,rv.length);rv.push(m(res[u]*res[v]))}return [mid.get(key),sg(i)*sg(j)]}
 function valVar(h,q){const key=h*3+q;if(!fvars[key]){fvars[key]=[rv.length,1];rv.push(h)}return fvars[key]}
 function term(t,u,v,c=1){if(!u||!v)return;let [k,sgn]=mono(u,v);t.push([k,c*sgn])}
 function normTerms(t,i,j){for(let w of [x,y]){term(t,w[i],w[i]);term(t,w[j],w[j]);term(t,w[i],w[j],-2)}}
 const clauseLists=[],forces=[],seen=Array(7).fill(false);
 for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
  const h=F.norm(F.sub(C[i],C[j])),t=[];normTerms(t,i,j);
  if(B[h]===1){forces.push(t.concat([[valVar(h,0)[0],-1]]));continue}
  if(B[h]!==2)continue;
  if(h0[h]>=0){const k=h0[h];term(t,a,a,-1);term(t,x[k],x[k],-1);term(t,y[k],y[k],-1);
   const A=t.slice(),B2=t.slice();term(A,a,x[k],2);term(B2,a,x[k],-2);clauseLists.push([A,B2]);
  }else if(!seen[h]){seen[h]=true;forces.push(t.concat([[valVar(h,0)[0],-1]]))}
  else{clauseLists.push([t.concat([[valVar(h,0)[0],-1]]),t.concat([[valVar(h,1)[0],-1]])])}
 }
 const ix=Array(49).fill(-1);C.forEach((u,i)=>ix[u]=i);
 for(let z=0;z<C.length;z++)for(let i=z+1;i<C.length;i++)for(let j=i+1;j<C.length;j++){
  const u=F.sub(C[i],C[z]),v=F.sub(C[j],C[z]),h=F.norm(u),w=ix[F.add(C[i],v)];
  if(w<=z||w===i||w===j||B[h]!==1||B[F.norm(v)]!==1||(h!==F.norm(v)&&m((u%7)*Math.floor(v/7)-(v%7)*Math.floor(u/7))===0))continue;
  for(let coord of [x,y]){const roots=new Set(coord.map(Math.abs));for(let t of roots){let r=[];term(r,t,coord[z]);term(r,t,coord[w]);term(r,t,coord[i],-1);term(r,t,coord[j],-1);forces.push(r)}}
 }

// If an actual horizontal/vertical pin pair has equal singleton radii to
// an observer, the aligned coordinate is its exact arithmetic midpoint.
 function identity(c,coeffs) {
   for (const t of new Set(c.map(Math.abs))) {
     const z=[]; for (const [w,k] of coeffs) term(z,t,w,k);
     forces.push(z);
   }
 }
 for (const [c,o] of [[x,y],[y,x]]) {
   for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)if(o[i]===o[j]){
      for(let k=0;k<C.length;k++)if(i!==k&&j!==k){
        const h=F.norm(F.sub(C[i],C[k]));
        if(B[h]===1&&h===F.norm(F.sub(C[j],C[k])))
           identity(c,[[c[k],2],[c[i],-1],[c[j],-1]]);
      }
      for(let k=0;k<C.length;k++)for(let l=0;l<k;l++){
        if(k===i||k===j||l===i||l===j)continue;
        const h=F.norm(F.sub(C[i],C[k])),g=F.norm(F.sub(C[j],C[k]));
        if(B[h]===1&&B[g]===1&&h===F.norm(F.sub(C[i],C[l]))&&g===F.norm(F.sub(C[j],C[l]))){
          identity(c,[[c[k],1],[c[l],-1]]);
          identity(o,[[o[k],1],[o[l],1],[o[i],-2]]);
        }
      }
    }
 }
 const D=rv.length,rows=Array(D),logs=[];let nodes=0,capped=false;
 function make(terms){const r=new Uint8Array(D+1);let s=0;for(const [k,c]of terms){r[k]=m(r[k]+c);s+=c*rv[k]}if(m(s)!==0){r.fill(0);r[D]=1;return r}r[D]=m(s/7);return r}
 function reduce(t){for(let i=D-1;i>=0;i--){let k=t[i],r=rows[i];if(!r||!k)continue;for(let j=0;j<=i;j++)if(r[j])t[j]=m(t[j]-k*r[j]);t[D]=m(t[D]-k*r[D])}let i=D-1;while(i>=0&&!t[i])i--;return i}
 function put(t){t=t.slice();let i=reduce(t);if(i<0)return !t[D];let k=ds[t[i]];for(let j=0;j<=D;j++)t[j]=m(t[j]*k);rows[i]=t;logs.push(i);return true}
 function undo(i){while(logs.length>i)rows[logs.pop()]=null}
 for(const r of forces)if(!put(make(r)))return {ok:false,nodes,rank:logs.length,vars:D};
 function solve(P){if(++nodes>limit){capped=true;return true}const ck=logs.length;
  for(;;){let Q=[],changed=false,branch=null,bs=1000000;for(const p of P){
   let a=p[0].slice(),b=p[1].slice(),i=reduce(a),j=reduce(b);if(i<0&&!a[D]||j<0&&!b[D])continue;
   if(i<0&&j<0){undo(ck);return false}if(i<0||j<0){if(!put(i<0?p[1]:p[0]))throw Error('prop');changed=true;continue}
   Q.push(p);let nz=0;for(let j=0;j<D;j++)if(a[j]||b[j])nz++;if(nz<bs){branch=p;bs=nz}
  }if(!Q.length){undo(ck);return true}if(changed){P=Q;continue}
   let k=logs.length;for(const t of branch){if(put(t)&&solve(Q)){undo(ck);return true}undo(k)}undo(ck);return false
  }}

 const P=clauseLists.map(ab=>ab.map(make));
 if(P.length&&D-logs.length<=48){
 const prem=P.map(ab=>ab.map(t=>{let r=t.slice();reduce(r);return r}));
 const xl=clauseXL(prem,rows,3); if(xl.bad)return {ok:false,nodes,capped,vars:D,xl:xl.rank}
 }
 return {ok:solve(P),nodes,capped,vars:D}
}
function reflectedQuad(banks,early=true){
 const {sub,norm,conj,neg,dot,mod}=field7(),all=Array.from({length:48},(_,i)=>i+1),directions=[1,7,16,19],os=Array.from({length:7},()=>[]);
 for(let q of all){let o=[...new Set([q,neg(q),conj(q),neg(conj(q))])].sort((a,b)=>a-b);if(o[0]===q)os[norm(q)].push(o)}
 const rows=[];
 for(const B0 of banks){const B=[0,...B0],K=B.reduce((a,b)=>a+b,0),goal=2*K+2,S=[1,2,3,4,5,6].filter(h=>B[h]>1),U=[1,2,3,4,5,6].filter(h=>B[h]===1),lift=liftSystem(U),dirs=Array(49).fill(0);let templates=0,tests=0,possible=0,example=null;const memo=new Map();let checked=0,failed=0,lnodes=0,capped=0;
function probe(C){const X=C.slice().sort((a,b)=>a-b),key=X.map(v=>v+':'+(v%7===0&&caps[v]?1:0)).join(',');if(memo.has(key))return memo.get(key);const res=quadLift(X,B,caps,30000);checked++;if(!res.ok)failed++;if(res.capped)capped++;lnodes+=res.nodes;memo.set(key,res.ok);return res.ok}
function star(C,M,v,ori){if(!ori)return true;const T=C.filter((_,i)=>M[i]===2).concat(v);
 for(let p of T){const ct=Array(7).fill(0);for(let w of T)if(p!==w){const h=norm(sub(p,w));if(++ct[h]>=B[h])return false}}
 
 return true}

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
   function extend(i,m,dom){if(early&&possible)return;tests++;if(m>=goal){if(!probe(chosen))return;possible++;if(!example)example=[chosen.slice(),size.slice(),angles.slice(),extra,caps.slice()];return}
    let pot=m;for(let l=i;l<V.length;l++)pot+=dom[l]?(dom[l]>1?2:1):0;if(pot<goal)return;while(!dom[i])i++;const p=V[i],mask=dom[i];const lmark=lift.add(p);
    if(lmark!==-1){for(let d=4;d>=0;d--)if(mask>>d&1&&star(chosen,size,p,ds[d])){const dm=dom.slice();let rem=m+(d?2:1);for(let l=i+1;l<V.length;l++){dm[l]&=compat[p][V[l]][d];rem+=dm[l]?(dm[l]>1?2:1):0}if(rem<goal)continue;chosen.push(p);size.push(d?2:1);angles.push(ds[d]);extend(i+1,m+(d?2:1),dm);chosen.pop();size.pop();angles.pop();if(early&&possible)break}lift.remove(lmark)}
    extend(i+1,m,dom);
   }
   extend(0,2,init);lift.remove(sg);if(early&&possible)break;
  }
 }
 choices(0);rows.push({B:B0,K,templates,tests,possible,checked,failed,capped,lnodes,example});
 }return rows
}
function banks(K,lo=3){const ans=[],seen=new Set;function rec(a,left){if(a.length===6){if(left||a.filter(x=>x>=2).length<lo)return;const k=a.join('');if(seen.has(k))return;for(let r of [1,2,4]){const b=[];for(let h=1;h<=6;h++)b[r*h%7-1]=a[h-1];seen.add(b.join(''))}ans.push(a);return}for(let v=1;v<=Math.min(7,left-5+a.length);v++)rec(a.concat(v),left-v)}rec([],K);return ans}
const out = {};
for (const k of [7,8,10]) {
 const rows=reflectedQuad(banks(k,k===10?2:1),true);
 if(rows.some(r=>r.possible||r.capped))throw Error('incomplete palette '+k);
 out[k]=rows;
}
console.log(JSON.stringify(out,null,2));
