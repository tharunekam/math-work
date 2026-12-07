function polynomialCurve(prime) {
 const mod=x=>((x%prime)+prime)%prime;
 function trim(a){while(a.length&&!a[a.length-1])a.pop();return a;}
 function add(a,b){const r=Array(Math.max(a.length,b.length));for(let i=0;i<r.length;i++)r[i]=mod((a[i]||0)+(b[i]||0));return trim(r);}
 const sc=(a,b)=>trim(a.map(x=>mod(b*x))),sub=(a,b)=>add(a,sc(b,-1));
 function mul(a,b){if(!a.length||!b.length)return[];const r=Array(a.length+b.length-1).fill(0);for(let j=0;j<b.length;j++)if(b[j])for(let i=0;i<a.length;i++)r[i+j]+=a[i]*b[j];return trim(r.map(mod));}
 const sq=a=>mul(a,a);const inv=Array(prime).fill(0);for(let i=1;i<prime;i++)for(let j=1;j<prime;j++)if(i*j%prime===1){inv[i]=j;break;}
 function divide(a,b){const v=a.slice(),r=Array(Math.max(0,a.length-b.length+1)).fill(0),n=b.length-1,iv=inv[b[n]];while(v.length>=b.length){const j=v.length-b.length,scale=v.at(-1)*iv%prime;r[j]=scale;for(let i=0;i<=n;i++)v[i+j]=mod(v[i+j]-scale*b[i]);trim(v);}return[trim(r),v];}
 function gcd(a,b){while(b.length)[a,b]=[b,divide(a,b)[1]];return sc(a,inv[a.at(-1)]);}
 function rational(n,d){if(!d.length)throw Error('infinite');const g=gcd(n,d),u=divide(n,g),v=divide(d,g);if(u[1].length||v[1].length)throw Error('gcd');return[u[0],v[0]];}
 const D=[8,10,-1].map(mod),N=[-8,-6,1].map(mod),F=[64,0,76,0,1].map(mod),G=[-40,-2,5].map(mod),GF=mul(F,G),D2=sq(D);
 const P=sc(mul(mul(mul(D,[-4,1].map(mod)),[2,1]),F),6),Q=sc(mul(mul(D,[0,1]),sq(G)),4),PQ=mul(P,Q);
 const inputs=[[[],mul(D2,D)],[[-56,2,1].map(mod),[18432,-7680,4224,-288,-336,48].map(mod)],[add(sc(N,4),D),sc(mul(mul(add(sc(N,2),D),add(sc(N,3),D)),add(sc(N,4),sc(D,3))),4)]];
 const points=inputs.map(([x,y])=>[mul(GF,add(D,x)),mul(GF,y)]);
return {mod,trim,add,sc,sub,mul,sq,inv,divide,gcd,rational,D,N,F,G,GF,D2,P,Q,PQ,inputs,points};
}




function quadraticModels(p){
 const mod=n=>(n%p+p)%p,sc=(a,b)=>trim(a.map(x=>mod(x*b))),trim=a=>{while(a.length&&!a.at(-1))a.pop();return a},add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,j)=>mod((a[j]||0)+(b[j]||0)))),mul=(a,b)=>{if(!a.length||!b.length)return[];let r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return trim(r.map(mod))};
 const iv=Array(p).fill(0);iv[1]=1;for(let x=2;x<p;x++)iv[x]=mod(-Math.floor(p/x)*iv[p%x]);
 const monic=a=>sc(a,iv[a.at(-1)]),div=(a,b)=>{a=a.slice();let q=Array(Math.max(0,a.length-b.length+1)).fill(0),ivb=iv[b.at(-1)];while(a.length>=b.length){let j=a.length-b.length,c=a.at(-1)*ivb%p;q[j]=c;for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-c*b[i]);trim(a)}return [q,a]},gcd=(a,b)=>{while(b.length)[a,b]=[b,div(a,b)[1]];return monic(a)};
 const D=[8,10,p-1],d2=mul(D,D),d3=mul(D,d2),G=[-40,-2,5].map(mod),F=[64,0,76,0,1].map(mod),good=[];for(let m=0;m<p;m++)for(let b=0;b<p;b++)for(let c=0;c<p;c++){let A=trim([c,b,m]),f=mul(mul(add(D,A),add(d2,mul(G,A))),add(d3,mul(F,A)));if(!f.length){good.push([m,b,c,-1]);continue}let derivative=trim(f.slice(1).map((v,j)=>v*(j+1)%p)),g=gcd(f,derivative),w=div(f,g)[0];if(2*(w.length-1)-(f.length-1)>2)continue;let parity=0;
  for(let k=1;w.length>1;k++){let y=gcd(w,g);if(k%2)parity+=w.length-y.length;if(parity>2)break;w=y;g=div(g,y)[0]}
  if(parity<=2)good.push([m,b,c,parity]);}
 return good;
}

function sparseModels(p,m){
 const C=polynomialCurve(p),{mul,add,sc,sub,divide,gcd,inv,D,G,F,mod,sq}=C,d2=sq(D),d3=mul(D,d2),S=mul(mul(D,sub(D,G)),sub(d2,F)),good=[],seen=new Set,monic=a=>sc(a,inv[a.at(-1)]),qpoly=k=>{let a=[1],out=[];for(let i=0;i<p**k;i++){let z=i,v=Array(k);for(let j=0;j<k;j++){v[j]=z%p;z=Math.floor(z/p)}out.push([...v,1])}return out};
 let remain=monic(S),parts=[];for(let deg=1;2*deg<=S.length-1&&remain.length>1;deg++)for(const f of qpoly(deg)){let [q,r]=divide(remain,f);if(!r.length){parts.push(f);remain=q;if(!q.length||q.length-1<deg)break}}if(remain.length>1)parts.push(remain);if(parts.reduce((a,b)=>mul(a,b),[1]).join(',')!==monic(S).join(','))throw Error('fixed factors');const divs=[[1]];for(const f of parts)divs.push(...divs.map(a=>mul(a,f)));
 const maxResid=2-m%2,Ucache=new Map,forms=k=>{if(!Ucache.has(k))Ucache.set(k,qpoly(k));return Ucache.get(k)};
 function parityDegree(f,cap){if(!f.length)return -1;let dp=f.slice(1).map((v,j)=>v*(j+1)%p);while(dp.length&&!dp.at(-1))dp.pop();if(!dp.length){if(f.length===1)return 0;return parityDegree(f.filter((_,i)=>i%p===0),cap)}
 let g=gcd(f,dp),w=divide(f,g)[0],count=0;if(2*(w.length-1)-(f.length-1)>cap)return cap+1;
 for(let k=1;w.length>1;k++){let y=gcd(w,g);if(k%2)count+=w.length-y.length;if(count>cap)return count;w=y;g=divide(g,y)[0]}if(g.length>1)count+=parityDegree(g.filter((_,i)=>i%p===0),cap-count);return count}
 const S2=mul(mul(D,sub(D,G)),sub(mul(D,G),F));function off(f,s){while(f.length>1){let g=gcd(f,s);if(g.length<=1)break;f=divide(f,g)[0]}return f}
 let trials=0,pass=0,small=0;for(const T of divs)for(let v=0;v<=maxResid;v++){let j=m-(T.length-1)-v;if(j<0||j%2)continue;for(let V of forms(v)){if(v&&gcd(V,S).length>1)continue;if(v===2&&gcd(V,V.slice(1).map((x,i)=>x*(i+1)%p)).length>1)continue;
  for(let U of forms(j/2)){const A0=mul(mul(T,V),sq(U));for(let a=1;a<p;a++){trials++;let A=sub(sc(A0,a),D),L2=add(d2,mul(G,A)),L3=add(d3,mul(F,A)),odd=parityDegree(off(L2,S2),maxResid-v);
   if(odd>maxResid-v)continue;pass++;let L1=sc(A0,a),par=parityDegree(mul(mul(L1,L2),L3),maxResid);if(par<=maxResid){let key=A.join(',');if(!seen.has(key)){seen.add(key);good.push({A,par})}}}}}}
 return {p,m,trials,pass,good,parts};
}

function checkBranches(p){
 const f=cfField(p),{m,tr,ad,su,mu,gd,mon,dv,dif,sc,sqf}=f,D=[8,10,-1].map(m),G=[-40,-2,5].map(m),F=[64,0,76,0,1].map(m),R=[mu(D,su(D,G)),mu(D,su(mu(D,D),F)),mu(mu(D,D),su(mu(D,G),F))],constants=[[-8,-6,1],[-24,-14,3],[-56,2,1],[-8,2,7]],controls=[[[[0,1],[0,2]],[[192,208,8,-26,3],[1,2]]],[[[-8,-2,1],[0,1]],[[-8,-4,1],[1,2]],[[-8,6,1],[2,2]]],[[[-4,1],[0,1]],[[4,1],[1,1]],[[-6,1],[1,2]],[[4,-1,1],[2,2]]],[[[2,1],[0,1]],[[0,1],[0,2]],[[-2,1],[1,1]],[[4,3],[1,2]],[[16,2,1],[2,2]]]];
 const ok=(t,s)=>{if(!t)throw Error(s)};
 for(const a of [D,G,...R])ok(gd(a,F).length===1,'F boundary interference');
 ok(gd(F,dif(F)).length===1,'F squarefree');
 const out=[];for(let i=0;i<4;i++){let A=constants[i].map(m),orig=[ad(D,A),ad(mu(D,D),mu(G,A)),ad(mu(D,mu(D,D)),mu(F,A))],prod=[[1],[1],[1]],sites=[1];
  for(let [raw,[u,v]] of controls[i]){const a=raw.map(m);sites=mu(sites,a);if(u===v)ok(gd(a,[[1],G,F][u]).length===1,'double nonunit');
   else{let j=u===0&&v===1?0:u===0&&v===2?1:2;let g=gd(a,R[j]);ok(g.length===a.length&&gd(a,dv(R[j],g)[0]).length===1,'crossing support');ok(gd(a,[[1],G,F][u]).length===1,'crossing multiplier')}
   prod[u]=mu(prod[u],a);prod[v]=mu(prod[v],a)}
  ok(gd(sites,dif(sites)).length===1,'sites collide');
  ok(orig.every((a,i)=>mon(a).join(',')===mon(prod[i]).join(',')),'factor identity');
  const inf=orig.map((a,j)=>2*j+3-a.length);ok(sites.length-1+(inf.some(x=>x)?1:0)===6,'total');
  out.push({numerator:constants[i],infinity:inf,finiteSites:sites.length-1});
 }
return out
}

import {cfField} from './continued-fractions.mjs';

export {quadraticModels,sparseModels,checkBranches};

