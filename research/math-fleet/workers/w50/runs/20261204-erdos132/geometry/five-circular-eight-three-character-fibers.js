'use strict';
const legacy=require('./six-higher-eight-pin-curve-sieve.js');
const {cyclo}=legacy;
function charFiber(K,id,order=1,at=37,fixed=null,field=legacy){const {pg,pl,mon,modp,pow,ofroot}=field,P=BigInt(field.prime||65521);const [a,b,n]=id,phi=cyclo(n),e=phi.length-1,Z=ofroot(order,n),one=new Map([[0,1n]]),trim=p=>{while(p.length&&!p.at(-1).size)p.pop();return p;},md=(x,h)=>(x%h+h)%h,abs=x=>x<0n?-x:x,bg=(a,b)=>b?bg(b,a%b):abs(a);
 let u=0,v;if(fixed){[u,v]=fixed;if(a||b)throw Error('fixed core must have zero parameter exponents');}else{while((1-a*u)%b)u++;v=(1-a*u)/b;if(a*u+b*v!==1)throw Error('bad character lift');}if(e>32)throw Error('cyclotomic basis exceeds exponent encoding');const basis=[];for(let j=0;j<n;j++){const z=Array(n+1).fill(0n);z[j]=1n;for(let k=j;k>=e;k--)if(z[k]){const c=z[k];for(let h=0;h<=e;h++)z[k-e+h]-=c*BigInt(phi[h]);}basis.push(z.slice(0,e));}
 const put=(r,k,z)=>{if(z){const c=(r.get(k)||0n)+z;if(c)r.set(k,c);else r.delete(k);}};
 function times(P,Q){const r=new Map();for(const [i,c] of P)for(const [j,d] of Q){const ix=md(i,32),iy=md(j,32),x=(i-ix)+(j-iy),v=basis[(ix+iy)%n],m=c*d;for(let k=0;k<e;k++)if(v[k])put(r,x+k,m*v[k]);}return r;}
 function minus(p,q){const r=new Map(p);for(const [i,d] of q)put(r,i,-d);return r;}
 const unit=[one],zero=()=>new Map();function norm(p){p=trim(p);while(p.length&&!p[0].size)p=p.slice(1);if(!p.length)return [];if(p.length===1)return unit;
 let d=0n,m=Infinity;for(const c of p)for(const [i,t] of c){d=bg(d,t);m=Math.min(m,i-md(i,32));}return p.map(c=>new Map([...c].map(([i,t])=>[i-m,t/d])));}
 function cast(t){if(!t.size)return [];const entries=[...t].map(([k,z])=>[...K.unpack(k),BigInt(z)]),s=Math.min(...entries.map(z=>z[2])),rows=[];for(const [i,j,h,c] of entries){while(rows.length<=h-s)rows.push(zero());const x=b*i-a*j,phase=md(u*i+v*j,n),V=basis[phase];for(let w=0;w<e;w++)put(rows[h-s],32*x+w,V[w]*c);}return norm(rows);}
 const ev=p=>{const q=p.map(c=>{let val=0;for(const [i,t] of c){const j=md(i,32),d=(i-j)/32;val=modp(val+modp(Number(t%P))*modp(pow(at,d)*pow(Z,j)));}return val;});while(q.length&&!q.at(-1))q.pop();return q;};
 function rem(P,Q,ret=false){if(!Q.length)throw Error('empty denominator');let A=P.slice(),out=[];while(A.length>=Q.length){const k=A.length-Q.length,c=A.at(-1),d=Q.at(-1);if(ret){out=out.map(p=>times(p,d));while(out.length<=k)out.push(zero());const h=new Map(out[k]);for(const [i,t] of c)put(h,i,t);out[k]=h;}A=A.map(p=>times(p,d));for(let j=0;j<Q.length;j++)A[k+j]=minus(A[k+j],times(c,Q[j]));A=trim(A);}
 if(ret&&A.length)throw Error('inexact fraction-field division');return norm(ret?out:A);}
 function gcd(P,Q){while(Q.length>1){if(P.length<Q.length){[P,Q]=[Q,P];continue;}const r=rem(P,Q);[P,Q]=[Q,r];}return Q.length?unit:P;}
 const disc=K.H.map(cast);for(let i=0;i<8;i++)for(let j=0;j<i;j++)disc.push(cast(K.sub(K.H[i],K.H[j])));const good=disc.every(p=>p.length),cache=disc.filter(c=>c.length>1).map(c=>[c,ev(c)]);
 function projected(word){if(!good)return {word,mask:[]};const z=K.build(word),J=cast(z.off);if(!J.length)return {word,mask:[]};const F=[cast(z.r1),cast(z.r2)],groups=z.extra.map(cast),base=F.filter(p=>p.length);if(base.some(t=>t.length===1))return {word,mask:[]};const guards=J.length>1?[...cache,[J,ev(J)]]:cache;
 function possible(seed,forms){if(!seed.length)return null;let p=seed,h=ev(p);if(h.length!==p.length)return null;for(const [c,cm] of guards){if(h.length<=1)return [];if(pg(h,cm).length<=1)continue;for(;;){const g=gcd(p,c);if(g.length<=1)break;p=rem(p,g,true);h=ev(p);if(h.length!==p.length)return null;if(h.length<=1||pg(h,cm).length<=1)break;}}
 for(const q of forms)if(q.length){h=pg(h,ev(q));if(h.length<=1)return [];}return h;}
 let total=[1];if(base.length){const seed=base.reduce((a,b)=>a.length<=b.length?a:b),s=possible(seed,base);if(s===null)return {word,wild:true};if(s.length<2)return {word,mask:[]};for(const q of groups){const h=q.length?pg(s,ev(q)):s;if(h.length>1)total=pl(total,h);}}
 else for(const q of groups){const h=possible(q,[]);if(h===null)return {word,wild:true};if(h.length>1)total=pl(total,h);}return {word,mask:total.length>1?mon(total):[]};}
 return {projected,good};}
module.exports={charFiber};