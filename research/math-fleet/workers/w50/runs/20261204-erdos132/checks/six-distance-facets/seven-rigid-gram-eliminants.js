'use strict';
function gramAlgebra(word,N=7,trace=null){
 const vars=[1,16,256,4096,65536].slice(0,Math.max(...Array.from(word,Number))),pow=(m,i)=>Math.floor(m/vars[i])%16,deg=m=>vars.reduce((v,_,i)=>v+pow(m,i),0);
 const g=(a,b)=>b?g(b,a%b):a<0n?-a:a,key=p=>[...p].sort((a,b)=>b[0]-a[0]).join(';'),unit=m=>new Map([[m,1n]]),one=unit(0),zero=new Map();
 function put(p,m,x){if(!x)return;x+=(p.get(m)||0n);if(x)p.set(m,x);else p.delete(m);}
 function add(p,q,k=1n){const a=new Map(p);for(const [m,v]of q)put(a,m,k*v);return a;}
 function prod(p,q){const a=new Map();for(const [m,v]of p)for(const [n,u]of q)put(a,m+n,v*u);return a;}
 function shift(p,k){if(!k)return p;const q=new Map([...p].map(([m,x])=>[m+k,x]));if(trace)q.derivation={kind:'shift',k,a:p.derivation};return q;}
 function primitive(p){if(!p.size)return p;const gc=[...p.values()].reduce(g,0n)*(p.get(Math.max(...p.keys()))<0n?-1n:1n);if(gc===1n)return p;
   const q=new Map([...p].map(([m,x])=>[m,x/gc]));if(trace)q.derivation={kind:'lin',d:gc,left:p.derivation,alpha:1n,beta:0n};return q;}
 const W=Array.from({length:N},()=>Array(N).fill(-1));let t=0;for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)W[i][j]=W[j][i]=+word[t++];if(W[0][1]!==0)throw Error('non-normal word');const hues=[one,...vars.map(unit)],D=(i,j)=>i===j?zero:hues[W[i][j]];
 const H=Array.from({length:N-1},(_,i)=>Array.from({length:N-1},(_,j)=>add(add(D(0,i+1),D(0,j+1)),D(i+1,j+1),-1n))),trip=[];
 for(let i=0;i<N-1;i++)for(let j=i+1;j<N-1;j++)for(let k=j+1;k<N-1;k++)trip.push([i,j,k]);
 const pol=new Map();for(let i=0;i<trip.length;i++)for(let j=i;j<trip.length;j++){const [a,b,c]=trip[i],[u,v,w]=trip[j];let p=zero;for(const [r,s,t]of [[u,v,w],[v,w,u],[w,u,v]])p=add(p,prod(H[a][r],add(prod(H[b][s],H[c][t]),prod(H[b][t],H[c][s]),-1n)));if(trace&&p.size){const digits=[0,...trip[i].map(x=>x+1),...trip[j].map(x=>x+1)];p.derivation={kind:'minor',code:digits.reduce((z,v,k)=>z+v*16**k,0),p};}p=primitive(p);if(p.size)pol.set(key(p),p);}
 function divide(p,i,y){const x=vars[i],q=new Map(),a=new Map(p);for(let h=12;h>=1;h--)for(const [m,v]of [...a])if(pow(m,i)===h){a.delete(m);put(q,m-x,v);if(y!==-1)put(a,m-x+y,v);}return a.size?null:q;}
 function strip(p){let removed=0;const initial=p,factors=[];for(let i=0;i<vars.length;i++)for(const y of [-1,0,...vars.slice(0,i)])while(p.size){const q=divide(p,i,y);if(q===null)break;p=q;removed++;if(trace)factors.push([vars[i],y]);}if(trace&&removed)p.derivation={kind:"factor",factors,p,a:initial.derivation};return [p,removed];}
 const order=(a,b)=>deg(b)-deg(a)||b-a;
 function matrix(P,cmp){const M=[...new Set(P.flatMap(p=>[...p.keys()]))].sort(cmp),idx=new Map(M.map((m,i)=>[m,i])),rows=Array(M.length).fill(null),piv=[];
   function norm(r){let d=0n;for(let k=0;k<r.length&&d!==1n;k++)d=g(d,r[k]);if(d>1n)for(let k=0;k<r.length;k++)r[k]/=d;return d||1n;}
   function ax(r,u,j){let a=u[j],b=r[j],d=g(a,b);a/=d;b/=d;for(let k=0;k<r.length;k++)r[k]=r[k]*a-u[k]*b;const c=norm(r);if(trace)r.derivation={kind:"lin",d:c,alpha:a,left:r.derivation,beta:-b,right:u.derivation};}
   for(const p of P){const v=Array(M.length).fill(0n);if(trace)v.derivation=p.derivation;for(const [m,t]of p)v[idx.get(m)]=t;for(let j=0;j<M.length;j++){if(!v[j])continue;if(rows[j])ax(v,rows[j],j);else{rows[j]=v;piv.push(j);break;}}}
   piv.sort((a,b)=>b-a);for(const j of piv)for(const h of piv)if(h<j&&rows[h][j])ax(rows[h],rows[j],j);
   return piv.map(j=>{const p=new Map(rows[j].flatMap((v,i)=>v?[[M[i],v]]:[]));if(trace)p.derivation=rows[j].derivation;return primitive(p);});
 }
 const effective=new Map();for(const p of pol.values()){const q=primitive(strip(p)[0]);effective.set(key(q),q);}
 let basis=matrix([...effective.values()],order);
 function monomials(bound){const z=[];function go(i,b,m){if(i===vars.length){z.push(m);return;}for(let h=0;h<=b;h++)go(i+1,b-h,m+h*vars[i]);}go(0,bound,0);return z;}
 function close(D,steps=6){if(D>12)throw Error('monomial packing');for(let pass=0;pass<steps;pass++){const cells=new Map();for(const p of basis){const a=Math.max(...[...p.keys()].map(deg));for(const m of monomials(D-a)){const z=shift(p,m);cells.set(key(z),z);}}const r=matrix([...cells.values()],order),ext=[];
     for(const p of r){const [q,n]=strip(p);if(n)ext.push(q);}const next=matrix([...r,...ext],order);
     const stable=next.length===basis.length&&next.every((p,i)=>key(p)===key(basis[i]));basis=next;if(stable||!ext.length)break;
   }}
 function eliminants(){return vars.slice(0,Math.max(...Array.from(word,Number))).map((_,i)=>{const A=[];for(const p of basis){if([...p.keys()].every(m=>m===pow(m,i)*vars[i]))A.push(p);}
   if(!A.length){const B=matrix(basis,(a,b)=>(deg(b)-pow(b,i))-(deg(a)-pow(a,i))||order(a,b));for(const p of B){if([...p.keys()].every(m=>m===pow(m,i)*vars[i]))A.push(p);}}
   const p=A.sort((a,b)=>Math.max(...a.keys())-Math.max(...b.keys()))[0];if(trace)trace.targets[i]=p;
   return p?Array.from({length:1+Math.max(...[...p.keys()].map(m=>pow(m,i)))},(_,k)=>String(p.get(k*vars[i])||0n)):null;});}
 function consequences(requested){
   const leading=p=>[...p.keys()].sort(order)[0],pivots=basis.map(p=>[leading(p),p]).sort((a,b)=>order(a[0],b[0]));
   return requested.map(spec=>{
     const target=new Map(spec.map(([m,c])=>[m,BigInt(c)])),rest=new Map(target),weights=new Map();let den=1n;
     for(const [pivot,row] of pivots){const value=rest.get(pivot)||0n;if(!value)continue;
       const coeff=row.get(pivot),d=g(value,coeff),a=coeff/d,b=value/d;
       for(const [m,x] of rest)rest.set(m,a*x);for(const [m,x] of row)put(rest,m,-b*x);
       for(const [q,z] of weights)weights.set(q,a*z);weights.set(row,(weights.get(row)||0n)+b);den*=a;
       let common=den<0n?-den:den;
       for(const v of rest.values())common=g(common,v);
       for(const v of weights.values())common=g(common,v);
       if(common>1n){den/=common;for(const [m,v] of rest)rest.set(m,v/common);for(const [q,v] of weights)weights.set(q,v/common);}
     }
     if(rest.size)return null;
     if(trace){let expr=null;for(const [p,a] of weights){if(!a)continue;expr=expr?
       {kind:'lin',d:1n,left:expr,alpha:1n,beta:a,right:p.derivation}:
       {kind:'lin',d:1n,left:p.derivation,alpha:a,beta:0n};}
       if(!expr)throw Error('a requested consequence may not be the zero polynomial');
       target.derivation={kind:'lin',d:den,left:expr,alpha:1n,beta:0n};}
     return target;
   });
 }
 return {close,eliminants,consequences,size:()=>basis.length,impossible:()=>basis.some(p=>p.size===1&&p.has(0))};
}
module.exports=gramAlgebra;
