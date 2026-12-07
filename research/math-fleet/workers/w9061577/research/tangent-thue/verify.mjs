import { readFileSync } from "node:fs";

function tangent(P){
 const [a,b,c,d]=P.map(BigInt),dot=(u,v)=>u.reduce((t,q,i)=>t+q*v[i],0n),ab=x=>x<0n?-x:x;
 function eg(u,v){if(!v)return [ab(u),u<0n?-1n:1n,0n];let [g,s,t]=eg(v,u%v);return [g,t,s-u/v*t];}
 let A=[a,b,c].map(q=>3n*q*q-d*d),g=eg(eg(A[0],A[1])[0],A[2])[0];A=A.map(q=>q/g);
 let [q,l,m]=eg(A[0],A[1]);let u=[A[1]/q,-A[0]/q,0n],v=[l*A[2],m*A[2],-q];
 for(;;){if(dot(v,v)<dot(u,u))[u,v]=[v,u];const sq=dot(u,u),t=dot(u,v),k=t<0n?-((-2n*t+sq)/(2n*sq)):(2n*t+sq)/(2n*sq);if(2n*ab(t)<=sq)break;v=v.map((x,i)=>x-k*u[i]);}
 const U=(m,k)=>u.map((x,i)=>x*m+v[i]*k),C=(m,k)=>U(m,k).reduce((y,x)=>y+x*x*x,0n),Q=(m,k)=>U(m,k).reduce((y,x,i)=>y+3n*[a,b,c][i]*x*x,0n);
 const c0=C(1n,0n),c3=C(0n,1n),M=C(1n,1n)-c0-c3,T=C(1n,-1n)-c0+c3,c1=(M-T)/2n,c2=(M+T)/2n,q0=Q(1n,0n),q2=Q(0n,1n),q1=Q(1n,1n)-q0-q2;
 const mat=[[c0,c1,c2,c3,0n],[0n,c0,c1,c2,c3],[q0,q1,q2,0n,0n],[0n,q0,q1,q2,0n],[0n,0n,q0,q1,q2]];
 function det(m){if(m.length===1)return m[0][0];return m[0].reduce((z,x,i)=>z+(i%2?-1n:1n)*x*det(m.slice(1).map(row=>row.filter((_,j)=>j!==i))),0n);}
 const reducedG=eg(eg(c0,c1)[0],eg(c2,c3)[0])[0],reducedQ=eg(eg(q0,q1)[0],q2)[0],R=ab(det(mat));
 const cross=[u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]];
 if(dot(u,A)!==0n || dot(v,A)!==0n || !(cross.every((x,i)=>x===A[i])||cross.every((x,i)=>x===-A[i])))throw Error("tangent lattice not saturated");
 return {c:String(reducedG),q:String(reducedQ),C0:[c0,c1,c2,c3].map(x=>String(x/reducedG)),Q0:[q0,q1,q2].map(x=>String(x/reducedQ)),bound:String(R*reducedQ/eg(reducedG,reducedQ)[0]/reducedG**2n/reducedQ**3n),p:P,u:u.map(String),v:v.map(String),C:[c0,c1,c2,c3].map(String),Q:[q0,q1,q2].map(String),R:String(ab(det(mat)))};
}

function tangentLattices(row,facts) {
 const C=row.C0.map(BigInt),Q=row.Q0.map(BigInt),cx=BigInt(row.c),qx=BigInt(row.q);
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),mod=(a,m)=>(a%m+m)%m;
 const gain=qx/gcd(cx,qx);
 function inv(a,m){a=mod(a,m);let x=a,y=m,s=1n,t=0n;while(y){let k=x/y;[x,y]=[y,x-k*y];[s,t]=[t,s-k*t];}if(x!==1n)throw Error("no inverse");return mod(s,m);}
 function trim(a){while(a.length&&!a.at(-1))a.pop();return a;}
 function pgcd(a,b,p){a=trim(a.map(x=>mod(x,p)));b=trim(b.map(x=>mod(x,p)));while(b.length){const k=inv(b.at(-1),p);while(a.length>=b.length){const f=a.at(-1)*k%p,off=a.length-b.length;for(let i=0;i<b.length;i++)a[off+i]=mod(a[off+i]-f*b[i],p);trim(a);}[a,b]=[b,a];}return a;}
 const evalp=(P,t,m)=>P.reduce((h,x)=>(h*t+x)%m,0n);
 function options(p,e){
   let arrays=[[1n,0,0n]],old=[];
   for(let v=1;v<=e;v++){
     const M=p**BigInt(v),previous=M/p,req=M/gcd(M,gain),next=[];
     for(let chart=0;chart<=1;chart++){
       const F=chart?C.slice().reverse():C,G=chart?Q.slice().reverse():Q;
       if(v===1){
         let roots=[];
         if(chart)roots=[0n];
         else if(p<100000n){for(let z=0n;z<p;z++)roots.push(z);}
         else{
            if(req===1n)throw Error("large unrestricted cubic");
            const h=pgcd(F.slice().reverse(),G.slice().reverse(),p);
            if(h.length===2)roots=[mod(-h[0]*inv(h[1],p),p)];
            else if(h.length>2)throw Error("large nonlinear gcd");
         }
         for(let z of roots)if(evalp(F,z,M)===0n&&evalp(G,z,req)===0n)next.push([M,chart,z]);
       }else for(const [oldm,c,z0]of old)if(c===chart){
         if(p>100000n)throw Error("large lift");for(let z=z0;z<M;z+=previous)if(evalp(F,z,M)===0n&&evalp(G,z,req)===0n)next.push([M,chart,z]);
       }
     }
     arrays.push(...next);old=next;if(!old.length)break;
   }
   return arrays;
 }
 const dot=(u,v)=>u[0]*v[0]+u[1]*v[1];
 function reduce(u,v){for(;;){if(dot(v,v)<dot(u,u))[u,v]=[v,u];const d=dot(u,u),t=dot(u,v);if(2n*abs(t)<=d)return [u,v];const q=t<0n?-((-2n*t+d)/(2n*d)):(2n*t+d)/(2n*d);v=v.map((x,i)=>x-q*u[i]);}}
 let cases=[[1n,[1n,0n],[0n,1n]]],counts=[];
 for(const [p0,e] of facts){const p=BigInt(p0),opts=options(p,e),more=[];counts.push([p0,opts.length]);for(const [D,u,v]of cases)for(const [m,c,z]of opts){if(m===1n){more.push([D,u,v]);continue;}const L=a=>c?a[1]-z*a[0]:a[0]-z*a[1],a=L(u),b=L(v);let U,V;if(b%p){const k=mod(-a*inv(b,m),m);U=u.map((x,i)=>x+k*v[i]);V=v.map(x=>m*x);}else{const k=mod(-b*inv(a,m),m);U=u.map(x=>m*x);V=v.map((x,i)=>x+k*u[i]);}[U,V]=reduce(U,V);more.push([D*m,U,V]);}cases=more;}
 return {counts,cases:cases.map(([d,u,v])=>[String(d),u.map(String),v.map(String)])};
}

function substitute(F,U,V){
 const [a,b,c,d]=F.map(BigInt),[x,y]=U.map(BigInt),[z,t]=V.map(BigInt);
 function f(x,y){return ((a*x+b*y)*x+c*y*y)*x+d*y*y*y;}
 const zero=f(x,y),last=f(z,t),both=f(x+z,y+t)-zero-last,diff=f(x-z,y-t)-zero+last;
 return [zero,(both-diff)/2n,(both+diff)/2n,last];
}

function tangentUnitSearch(row,lattices,H){
 const subst=substitute, abs=x=>x<0n?-x:x, M=(u,v)=>[0,1].map(i=>u[0]*v[0][i]+u[1]*v[1][i]);
 const coeff=row.C0.map(BigInt),a0=row.p.map(BigInt);
 const U0=row.u.map(BigInt),V0=row.v.map(BigInt),found=new Set(),integrals=new Set();
 const stats={lattices:0,convergents:0,smallTests:0,unitHits:0,maxSmall:0};
 const Ts=[[[1,0],[0,1]],[[0,1],[1,0]],[[1,1],[0,1]],[[1,-1],[0,1]],[[1,1],[1,0]],[[1,-1],[1,0]]].map(t=>t.map(v=>v.map(BigInt)));
 const evaluate=(F,x,y)=>((F[0]*x+F[1]*y)*x+F[2]*y*y)*x+F[3]*y*y*y;
 function floorRoot(F){
   const fn=t=>((F[0]*t+F[1])*t+F[2])*t+F[3];
   let lo=-1n,hi=1n;while(fn(lo)>=0n)lo*=2n;while(fn(hi)<0n)hi*=2n;
   while(hi-lo>1n){const m=(lo+hi)>>1n;if(fn(m)<0n)lo=m;else hi=m;}return lo;
 }
 for(const [DD,XX,YY]of lattices.cases){
   const D=BigInt(DD),B=[XX.map(BigInt),YY.map(BigInt)];let best=null;
   for(const T of Ts){
     const U=M(T[0],B),V=M(T[1],B),raw=subst(coeff,U,V);
     if(raw.some(x=>x%D))throw Error("lattice divisibility");
     const F=raw.map(x=>x/D*(raw[0]>0n?1n:-1n)),[a,b,c,d]=F;
     const negDisc=-(b*b*c*c-4n*a*c*c*c-4n*b*b*b*d-27n*a*a*d*d+18n*a*b*c*d);
     if(negDisc<=0n)throw Error("not a one-real-root cubic");
     const largest=[abs(b),abs(c),abs(d)].reduce((x,y)=>x>y?x:y),R=1n+(largest+a-1n)/a;
     let bound=(128n*a**3n*R**4n+negDisc-1n)/negDisc;
     if(bound>5n){for(let scale=256n;;scale*=scale){const lo=floorRoot([a,b*scale,c*scale**2n,d*scale**3n]),hi=lo+1n;
       const minAbs=lo>0n?lo:hi<0n?-hi:0n,endpoint=a*b>=0n?lo:hi;
       const low=3n*a*a*minAbs*minAbs+2n*a*b*endpoint*scale+(4n*a*c-b*b)*scale**2n;
       if(low>0n){const sharp=(8n*a*scale**2n+low-1n)/low;if(sharp<bound)bound=sharp;break;}
     }}
     if(!best||bound<best.bound)best={U,V,F,bound};
   }
   const {U,V,F,bound}=best;stats.lattices++;stats.maxSmall=Math.max(stats.maxSmall,Number(bound));
   if(bound>10000n)throw Error("small range requires separate handling");
   function check(x,y){
     const value=evaluate(F,x,y);if(abs(value)!==1n)return;stats.unitHits++;
     const [m,n]=M([x,y],[U,V]);
     const V3=U0.map((q,i)=>m*q+n*V0[i]);
     const cb=V3.reduce((t,z)=>t+z*z*z,0n), qb=V3.reduce((t,z,i)=>t+3n*a0[i]*z*z,0n);
     if(!cb||qb%cb)return;const nums=V3.map((z,i)=>a0[i]-qb/cb*z);
     if(nums.some(z=>z%a0[3]))return;
     const P=nums.map(z=>z/a0[3]),curve=z=>z*z*z-z;
     if(P.reduce((t,z)=>t+curve(z),0n)!==BigInt(row.N??210768))throw Error("reconstruction");
     integrals.add(P.join(","));if(P.every(z=>z%2n))found.add(P.join(","));
   }
   check(1n,0n);
   for(let y=1n;y<=bound;y++){
     const FF=F.map((c,i)=>c*y**BigInt(i)),center=floorRoot(FF);
     for(let x=center-bound-1n;x<=center+bound+2n;x++){stats.smallTests++;check(x,y);}
   }
   const maxY=(abs(U[0])+abs(U[1]))*(H+1n)/D+1n;
   let form=F.slice(),pm2=0n,pm1=1n,qm2=1n,qm1=0n;
   for(;;){
     const t=floorRoot(form),p=t*pm1+pm2,q=t*qm1+qm2;
     if(q>maxY)break;stats.convergents++;
     if(abs(evaluate(form,t,1n))===1n)check(p,q);
     [pm2,pm1]=[pm1,p];[qm2,qm1]=[qm1,q];
     const [a,b,c,d]=form;form=[evaluate(form,t,1n),3n*a*t*t+2n*b*t+c,3n*a*t+b,a].map(z=>-z);
   }
 }
 return {p:row.p,directionBound:String(H),stats,integrals:[...integrals],found:[...found]};
}

function verifyPrimeFactors(factors,cert){
 const checked=new Set(["2"]),pow=(a,e,p)=>{let t=1n;while(e){if(e%2n)t=t*a%p;a=a*a%p;e>>=1n;}return t;};
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
 function verify(p){
   if(checked.has(String(p)))return;
   let product=1n;for(const [s,e,w]of cert[String(p)]){const q=BigInt(s),a=BigInt(w);if(q>=p||q<2n||!Number.isInteger(e)||e<1)throw Error("bad factor chain");verify(q);
     if(pow(a,p-1n,p)!==1n||gcd(pow(a,(p-1n)/q,p)-1n,p)!==1n)throw Error("failed Lucas witness");
     product*=q**BigInt(e);
   }if(product!==p-1n)throw Error("incomplete p-1");checked.add(String(p));
 }for(let f of factors)for(const [p]of f)verify(BigInt(p));return checked.size;
}


function audit(data){
 const {seeds,certificates}=data, verifiedPrimes=verifyPrimeFactors(seeds.map(s=>s.factors),certificates),results=[];
 for(const input of seeds){
   const {P,N,factors,expected}=input,row={...tangent(P),N};
   const [a,b,c,d]=P.map(BigInt),N0=BigInt(N);
   if(a**3n+b**3n+c**3n-d*d*(a+b+c)!==N0*d**3n)throw Error("wrong surface");
   if(new Set(factors.map(e=>e[0])).size!==factors.length || factors.some(([,e])=>!Number.isInteger(e)||e<1) || factors.reduce((u,[p,e])=>u*BigInt(p)**BigInt(e),1n)!==BigInt(row.bound))throw Error("resultant bound factorization");
   const cf=row.C0.map(BigInt);
   let irr=0;for(let p=2;p<200;p++){let prime=true;for(let k=2;k*k<=p;k++)if(p%k===0)prime=false;if(!prime)continue;
     const m=BigInt(p);if(cf[0]%m && Array.from({length:p},(_,i)=>cf.reduce((a,b)=>(a*BigInt(i)+b)%m,0n)).every(x=>x!==0n)){irr=p;break;}
   }if(!irr)throw Error("irreducibility certificate missing");
   const H=10n**250n, physical=10n**240n, abs=x=>x<0n?-x:x;
   const hseed=[a,b,c].reduce((t,x)=>abs(x)>t?abs(x):t,0n),height=[...row.u,...row.v].reduce((t,x)=>abs(BigInt(x))>t?abs(BigInt(x)):t,0n);
   if(2n*height*(d*physical+hseed)>H)throw Error("direction bound too small");
   const la=tangentLattices(row,factors),s=tangentUnitSearch(row,la,H);
   if(expected && !s.found.includes(expected.join(",")))throw Error("positive control failed");
   results.push({N,P,cubic:row.C0,quadratic:row.Q0,resultantDivisorBound:row.bound,irreducibleAt:irr,projectiveOptions:la.counts,stats:s.stats,otherIntegralPoints:s.integrals,allOdd:s.found});
 }
 return {verifiedPrimes,physicalHeight:"10^240",directionHeight:"10^250",results};
}

const data=JSON.parse(readFileSync(new URL("cases.json",import.meta.url),"utf8"));
console.log(JSON.stringify(audit(data),null,2));
