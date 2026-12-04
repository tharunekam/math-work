function affineNodal(rows,cap=512){
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const r=a%b;a=b;b=r;}return a;}
function rat(n,d=1n){if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];}
const add=([a,b],[c,d])=>rat(a*d+b*c,b*d),sub=([a,b],[c,d])=>rat(a*d-b*c,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d),sc=(k,p)=>mul([BigInt(k),1n],p);
const cmp=([a,b],[c,d])=>a*d<b*c?-1:a*d>b*c?1:0,floor=([n,d])=>n>=0n?n/d:-((-n+d-1n)/d),ceil=q=>-floor(sc(-1,q)),zero=[0n,1n],one=[1n,1n],mone=[-1n,1n];
const iadd=(I,J)=>[add(I[0],J[0]),add(I[1],J[1])], imul=(I,J)=>{let x=[mul(I[0],J[0]),mul(I[0],J[1]),mul(I[1],J[0]),mul(I[1],J[1])].sort(cmp);return [x[0],x[3]];};
function isqrt(n){if(n<0n)throw Error("negative");if(n<2n)return n;let v=1n<<BigInt((n.toString(2).length+1)>>1);while(true){const t=(v+n/v)>>1n;if(t>=v)return v;v=t;}}
const sqr=n=>{if(n<0n)return null;const a=isqrt(n);return a*a===n?a:null;},grid=1n<<64n;
function sqrtI(q){if(q[0]<0n)throw Error("bad interval sqrt");const v=isqrt((q[0]*grid*grid)/q[1]);return [rat(v,grid),rat(v+1n,grid)];}
function roots(A,B,C){
 if(A<6n||B<11n||C<=0n||A>C||B>=C+A||3n*B>=A*A)return null;
 const f=x=>((x-A)*x+B)*x-C;let lo=0n,hi=A/3n;
 while(lo<hi){let t=(lo+hi+1n)>>1n;if(3n*t*t-2n*A*t+B>=0n)lo=t;else hi=t-1n;}
 if(f(lo)<0n)return null;hi=lo;lo=1n;while(lo<hi){let t=(lo+hi)>>1n;if(f(t)>=0n)hi=t;else lo=t+1n;}
 let a=lo;if(f(a)!==0n||C%a)return null;let u=A-a,disc=sqr(u*u-4n*C/a);if(disc===null||(u-disc)%2n)return null;let b=(u-disc)/2n,c=u-b;return a<b&&b<c?[a,b,c]:null;
}
function factor(v){if(v>10n**15n)throw Error("factor budget");let a=[],p=2n;while(p*p<=v){let e=0;while(v%p===0n){e++;v/=p;}if(e)a.push([p,e]);p=p===2n?3n:p+2n;}if(v>1n)a.push([v,1]);return a;}
function divisors(f,g){let e=new Map(f);for(let [p,v]of g)e.set(p,(e.get(p)||0)+2*v);let d=[1n];for(let [p,n]of e){let arr=d.slice(),b=1n;for(let t=1;t<=n;t++){b*=p;for(let v of arr)d.push(v*b);}}return d;}
const stats={profiles:rows.length,boundConfirmed:0,maxFirstEmpty:0,unfinished:0,affineMarkSets:0,hCandidates:0,finalModels:0},hits=[],unfinished=[],capcounts={},baseRef=[];
for(const row of rows){
 let g=BigInt(row.gap),rem=BigInt(row.x[0])%g,U=row.x.map(x=>(BigInt(x)-rem)/g);
 function VW(t){const [a,b,c]=t;return [a*b+b*c+c*a,a*b*c];}
 let T=U.slice(0,3),T2=U.slice(3),[V,W]=VW(T),[V2,W2]=VW(T2);
 if(V2<V){[T,T2]=[T2,T];[V,V2]=[V2,V];[W,W2]=[W2,W];}const S=T[0]+T[1]+T[2],v=V2-V;if(!v)throw Error("constant pair sum");
 const z=rat(W2-W,v),K=sub(rat(V+V2,2n),sc(2n*S,z)),kV=sub(K,rat(V)),D=add(sc(9,mul(z,z)),sc(3,K));
 const pol=[rat(8n),add(rat(8n*S),sc(72,z)),add(sub(sc(72n*S,z),sc(36,K)),sc(108,mul(z,z))),
  sub(sub(sc(-36n*S,K),rat(108n*W)),sc(108,mul(z,kV))),add(rat(-108n*S*W),sc(27,mul(kV,kV)))];
let rr=zero,rt=zero;
 for(const f of pol){const u=rr;rr=sub(rt,sc(6,mul(z,u)));rt=add(f,sc(3,mul(K,u)));}
 let common=false;if(rr[0]===0n){common=rt[0]===0n;}else{
  const t=rat(-rt[0]*rr[1],rt[1]*rr[0]);common=add(add(mul(t,t),sc(6,mul(z,t))),sc(-3,K))[0]===0n;
 }
 if(common){stats.cuspExcluded=(stats.cuspExcluded||0)+1;continue;}
  function possible(b){const t=BigInt(b),top=add(D,rat(1n,t*t));if(top[0]<0n)return[];const a=sqrtI(D[0]>0n?D:zero),c=sqrtI(top),mid=sc(-3,z);
  const boxes=[[sub(mid,c[1]),sub(mid,a[0])],[add(mid,a[0]),add(mid,c[1])]],surv=[];
  for(const I of boxes){let x=[pol[0],pol[0]];for(let j=1;j<pol.length;j++)x=iadd(imul(x,I),[pol[j],pol[j]]);
   const sLo=add(rat(S),I[0]),sHi=add(rat(S),I[1]),absLo=sLo[0]<0n?sc(-1,sLo):sLo,absHi=sHi[0]<0n?sc(-1,sHi):sHi;const th=mul(rat(8n,t**3n),cmp(absLo,absHi)>0?absLo:absHi);if(cmp(x[0],th)>0||cmp(x[1],sc(-1,th))<0)continue;surv.push(I);
  }return surv;
 }
 let bound=1;while(possible(bound).length&&bound<=cap)bound*=2;if(bound>cap){stats.unfinished++;unfinished.push([row.c,row.m]);bound=cap+1;}else{stats.boundConfirmed++;stats.maxFirstEmpty=Math.max(stats.maxFirstEmpty,bound);capcounts[bound]=(capcounts[bound]||0)+1;}
 const fv=factor(v);let used=new Set;
 for(let b=1;b<bound;b++){const pis=possible(b);if(!pis.length)break;for(const sign of [1,-1]){
 const L=BigInt(b*sign),ds=divisors(fv,factor(BigInt(b)));for(let I of pis){I=imul(I,[rat(L),rat(L)]);const lo=ceil(mul(rat(1n,3n),sub(I[0],rat(11n,6n)))),hi=floor(mul(rat(1n,3n),I[1]));
  for(let N=lo;N<=hi;N++){const tag=L+","+N;if(used.has(tag))continue;used.add(tag);const Y=T.map(x=>L*x+N),Z=T2.map(x=>L*x+N);if([...Y,...Z].some(x=>x<=0n))continue;stats.affineMarkSets++;
   const [B1,W1]=VW(Y),[B2,W2]=VW(Z),vv=B2-B1,ww=W2-W1,ss=Y[0]+Y[1]+Y[2];if(vv<=0n||ww<=0n)continue;
   const H=B1+B2,k=W1+W2,YY=vv*ww,emin=YY/H+1n,emax1=YY/(H-2n),emax2=(vv*vv-1n)/(4n*ss),emax=emax1<emax2?emax1:emax2;if(emin>emax)continue;
   const minSq=ww*ww-2n*k*emax+emax*emax,maxSq=ww*ww-2n*k*emin+emin*emin;
   for(let h of ds){const d=h*h;if(d<minSq||d>maxSq)continue;stats.hCandidates++;const rt=sqr(4n*W1*W2+d);if(rt===null)continue;const e=k-rt;if(e<emin||e>emax||4n*e%d)continue;
    const C=4n*e/d,m=vv/h,nraw=-4n*ww+C*d;if(nraw%(4n*h))continue;const n=nraw/(4n*h),A=C*B1+2n*m*n,B=m*m-C*ss,cc=roots(A,B,C);if(!cc)continue;
    const xs=[...Y,...Z],ys=xs.map(x=>sqr(cc.reduce((p,a)=>p*(1n+a*x),1n)));if(ys.some(a=>a===null))throw Error("bad square");
    stats.finalModels++;hits.push({abc:cc.map(String),marks:xs.map(String),ys:ys.map(String),original:[row.c,row.m],L:String(L),N:String(N)});
   }
  }
 }}}
 if(row.c===24&&row.m===41)baseRef.push({bound,normalizedU:U.map(String),differentialChecked:!possible(2).length});
}
return {stats,capcounts,unfinished,baseRef,hits};
}
function shapes(D){
 function gcd(a,b){while(b){const z=a%b;a=b;b=z;}return a;}
 let rows=[],raw=0,reflect=0,zerov=0;
 function canon(A,B){const s=a=>a.slice().sort((a,b)=>a-b).join(",");return [s(A),s(B)].sort().join(";");}
 for(let b=2;b<=D;b++)for(let a=1;a<b;a++){const S=a+b;
 for(let u=1;3*u<S;u++)for(let t=u+1;2*t<S-u;t++){const q=S-u-t;if(q>D)continue;
 const A=[0,a,b],B=[u,t,q];if(new Set([...A,...B]).size!==6)continue;
 if([a,b,u,t,q].reduce(gcd)!==1)continue;raw++;if(a*b===u*t+t*q+q*u){zerov++;continue;}
 const d=Math.max(b,q),B1=A.map(x=>d-x),B2=B.map(x=>d-x);
 const key=canon(A,B);if(key>canon(B1,B2)){reflect++;continue;}
 rows.push({c:d,m:key,gap:1,x:[...A,...B]});
 }}
 return {D,raw,reflect,zerov,rows};
}
if(require.main===module){
 const s=shapes(48);const outcome=affineNodal(s.rows,256);
 const smooth=affineNodal([{c:"smooth",m:"42",gap:3,x:[748,34,13,238,493,64]}],2048);
 console.log(JSON.stringify({raw:s.raw,reflected:s.reflect,equalPairSums:s.zerov,classes:s.rows.length,outcome,smooth},null,2));
}
