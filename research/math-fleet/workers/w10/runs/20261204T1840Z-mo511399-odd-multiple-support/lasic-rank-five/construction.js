"use strict";

function ratios(B){
const sf=new Uint32Array(B+1);for(let i=1;i<=B;i++)sf[i]=i;for(let p=2;p*p<=B;p++)if(sf[p]===p){const q=p*p;for(let n=q;n<=B;n+=q){while(sf[n]%q===0)sf[n]/=q;}}
const gcd=(a,b)=>b?gcd(b,a%b):a;const out=[];let tested=0;
for(let c=2;c<=B;c++){const f=sf[c],d=Math.round(Math.sqrt(c/f));for(let j=1;j<d;j++){
 const b=f*(d*d-j*j),g=sf[b],s=Math.round(Math.sqrt(b/g));for(let k=s+1;;k++){const a=g*(k*k-s*s);if(a>B)break;if(gcd(gcd(a,b),c)!==1)continue;tested++;const y=Math.round(Math.sqrt(a*(a+c)));if(y*y===a*(a+c))out.push([a,b,c]);}
}}return {B,tested,out};}

function chooseScales(R,keep=500){
 function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){let t=a%b;a=b;b=t;}return a;}
 function divisors(n){let out=[];for(let d=1;d*d<=n;d++)if(!(n%d)){out.push(d);if(d*d!==n)out.push(n/d);}return out;}
 const all=new Map;let attempts=0;
 for(const r of R){const [a,b,c]=r,bb=[-BigInt(a),BigInt(b),BigInt(c)];
  const qs=new Set([1,...[a,b,c,a+b,a+c,c-b].flatMap(divisors)]);
  for(const pn of [1,2,3,5,7,11])for(const qn of qs){const p=BigInt(pn),q=BigInt(qn);if(gcd(p,q)!==1n)continue;
   const u=bb.reduce((x,y)=>x*y),p2=p*p,q2=q*q;if(u*u*p**6n===q**6n)continue;
   let D=bb.map((v,i)=>{let j=bb[(i+1)%3],k=bb[(i+2)%3];return v*(q2*q2+v*j*p2*q2+v*j*j*k*p2*p2);}),g=D.reduce(gcd);D=D.map(x=>x/g);if(D.includes(0n)||new Set(D).size<3)continue;
   const E=[-D[0]*D[1],-D[1]*D[2],-D[2]*D[0]].sort((a,b)=>a<b?-1:1),scale=gcd(E[2]-E[0],E[1]-E[0]),A=(E[1]-E[0])/scale,B=(E[2]-E[1])/scale;
   if(!A||!B)continue;attempts++;
   const key=A<B?A+","+B:B+","+A,row={r,pn,qn,H:A+B,S:D.reduce((v,x)=>v+(x<0n?-x:x),0n),key};
   const prior=all.get(key);if(!prior||row.S<prior.S)all.set(key,row);
  }
 }
 const sorted=[...all.values()].sort((a,b)=>a.H<b.H?-1:a.H>b.H?1:a.S<b.S?-1:1).slice(0,keep).map(v=>({...v,H:String(v.H),S:String(v.S)}));
 return {params:R.length,attempts,distinct:all.size,chosen:sorted};
}

function cubicPool(ratio,p0,q0,mode=2){
 const [a0,b0,c0]=ratio.map(BigInt),S=[-a0,b0,c0],p=BigInt(p0),q=BigInt(q0),p2=p*p,q2=q*q,tr=S[0]*S[1]*S[2],Qraw=tr*tr*p**6n-q**6n;if(!Qraw)return null;
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
 function rat(n,d=1n){if(!d)throw Error("rational denominator");if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return[n/g,d/g];}
 const add=([a,b],[c,d])=>rat(a*d+b*c,b*d),sub=([a,b],[c,d])=>rat(a*d-b*c,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c),sq=t=>mul(t,t),neg=([a,b])=>[-a,b],eq=([a,b],[c,d])=>a===c&&b===d;
 const D=S.map((v,i)=>{const n=S[(i+1)%3],o=S[(i+2)%3];return v*(q2*q2+v*n*p2*q2+v*n*n*o*p2*p2);}),g=D.reduce(gcd),abc=D.map(x=>x/g);
 if(abc.includes(0n)||new Set(abc).size<3)return null;
 const es=[-abc[0]*abc[1],-abc[1]*abc[2],-abc[2]*abc[0]].sort((a,b)=>a<b?-1:1),E=es.map(v=>rat(v)),AA=rat(-es.reduce((a,b)=>a+b)),BB=rat(es[0]*es[1]+es[1]*es[2]+es[2]*es[0]),zero=rat(0n);
 function isq(n){if(n<0n)return null;if(n<2n)return n;let t=1n<<BigInt((n.toString(2).length+1)>>1);while(true){let x=(t+n/t)>>1n;if(x>=t)return t*t===n?t:null;t=x;}}
 function rt([a,b]){const x=isq(a),y=isq(b);return x===null||y===null?null:rat(x,y);}
 function point(x){const h=E.map(e=>sub(x,e)).reduce(mul),y=rt(h);if(y===null)throw Error("published point formula failed "+ratio+" "+p+"/"+q);return[x,y];}
 function plus(P,Q){if(!P)return Q;if(!Q)return P;const [x,y]=P,[u,v]=Q;let m;
  if(eq(x,u)){if(add(y,v)[0]===0n)return null;m=div(add(add(mul(rat(3n),sq(x)),mul(rat(2n),mul(AA,x))),BB),mul(rat(2n),y));}else m=div(sub(v,y),sub(u,x));
  const t=sub(sub(sub(sq(m),AA),x),u);return[t,sub(mul(m,sub(x,t)),y)];
 }
 const xx=[zero,sq(rat(Qraw,2n*p*q*g)),...abc.map((x,i)=>{const j=(i+1)%3,k=(i+2)%3;return sub(rat(q2*abc[j]*(abc[k]-abc[j]),p2*S[j]*S[k]),rat(x*abc[j]));})],generators=xx.map(point);
 const sg=generators[1],rr=E.map(e=>rt(sub(sg[0],e)));if(rr.some(x=>x===null))throw Error("Diophantine half failed");
 let h0=null;for(let mask=0;mask<8;mask++){const R=rr.map((a,i)=>mask&(1<<i)?neg(a):a);if(!eq(R.reduce(mul),neg(sg[1])))continue;
  const T=add(add(mul(R[0],R[1]),mul(R[1],R[2])),mul(R[2],R[0])),X=add(sg[0],T),Y=sub(neg(sg[1]),mul(R.reduce(add),T));const c=plus([X,Y],[X,Y]);if(!c||!eq(c[0],sg[0]))throw Error("half verification");h0=[X,Y];break;
 }if(h0)generators.push(h0);
 const pts=[];for(let i=0;i<generators.length;i++){const F=generators[i];pts.push(F);if(mode>=2){pts.push(plus(F,F));for(let j=0;j<i;j++){pts.push(plus(F,generators[j]),plus(F,[generators[j][0],neg(generators[j][1])]));}}}
 const M=new Map;for(let P of pts){if(!P)continue;for(let k=-1;k<3;k++){let x=P[0];if(k>=0){const dd=sub(x,E[k]);if(!dd[0])continue;const j=(k+1)%3,l=(k+2)%3;x=add(E[k],div(rat((es[k]-es[j])*(es[k]-es[l])),dd));}
  M.set(x.join("/"),x);
 }}
 return {roots:es,marks:[...M.values()],abc,raw:xx,generators:generators.map(x=>x[0])};
}

function arbitraryOrigins(curve,cap=50000){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const z=a%b;a=b;b=z;}return a;}
 const lcm=(a,b)=>a/gcd(a,b)*b,rat=(a,b)=>{const z=gcd(a,b);return[a/z,b/z];};
 const E=curve.roots,[e0,e1,e2]=E,span=e2-e0;
 const M=curve.marks.filter(([n,d])=>n>e2*d+span*d).map(([n,d])=>({n,d,u:n-e0*d}));
 const stats={pool:curve.marks.length,above:M.length,pairs:0,triples:0,quadruples:0,fives:0,sixes:0,origins:0,skipped:0,maxFound:0},seen=new Set,hits=[],seeds=[];
 function visit(qnum,qden){const [n,d]=rat(qnum,qden),key=n+"/"+d;if(seen.has(key))return;seen.add(key);
  const es=E.map(e=>n-e*d);if(es[2]<=0n)return;const L=es.reduce(lcm),coeff=es.map(x=>L/x);stats.origins++;
  let xs=[];for(const t of M){if(d%t.d)continue;let x=(d/t.d)*t.n-n;if(x>0n&&x%L===0n)xs.push(x/L);}
  function isq(n){if(n<2n)return n;let v=1n<<BigInt((n.toString(2).length+1)>>1);while(true){const t=(v+n/v)>>1n;if(t>=v)return v*v===n?v:null;v=t;}}
  if(xs.length>=2){let ys=xs.map(x=>isq(coeff.reduce((p,a)=>p*(1n+a*x),1n)));if(ys.some(y=>y===null))return;
   stats.maxFound=Math.max(stats.maxFound,xs.length);const s={origin:key,coeff:coeff.map(String),xs:xs.map(String),ys:ys.map(String)};if(xs.length>=6)hits.push(s);else if(xs.length>=3)seeds.push(s);}
 }
 function walk(index,count,u,d){for(let i=index;i<M.length;i++){const x=M[i],v=gcd(x.u,u);if(v<=span*d||v<=span*x.d)continue;const q=lcm(d,x.d);if(v<=span*q)continue;
   const key=["","","pairs","triples","quadruples","fives","sixes"][count+1];stats[key]++;
   if(count===1){const t=v/(span*q);if(t<=50n){for(let k=1n;k<=t;k++)visit(e0*q*k+v,q*k);}}
   if(count===5){const t=v/(span*q);if(t>BigInt(cap)){stats.skipped++;continue;}for(let k=1n;k<=t;k++)visit(e0*q*k+v,q*k);}
   else walk(i+1,count+1,v,q);
 }}
 for(let i=0;i<M.length;i++)walk(i+1,1,M[i].u,M[i].d);
 return {stats,hits,seeds};
}

function smallModels(curve){const E=curve.roots;function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}const lcm=(a,b)=>a/gcd(a,b)*b,rs=[];
 for(const [n,d]of curve.marks){if(n<=d*E[2])continue;const D=E.map(x=>n-d*x),M=D.reduce(lcm),abc=D.map(x=>M/x),C=abc.reduce((a,b)=>a*b);
 if(C>10n**24n)continue;let xs=[];for(const [v,b]of curve.marks){if(d%b)continue;const z=d/b*v-n;if(z>0n&&z%M===0n)xs.push(z/M);}rs.push({abc:abc.map(String),C:String(C),origin:[String(n),String(d)],known:xs.map(String)});}
 return rs;}

function lokal(curve){
 const E=curve.roots,pr=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71],sq=pr.map(p=>{const a=new Set;for(let i=1;i<p;i++)a.add(i*i%p);return a;});
 function val(n,d){let z=0n;if(n<0n){z=1n;n=-n;}for(let i=0;i<pr.length;i++){let p=BigInt(pr[i]),a=n,b=d,k=0;while(a%p===0n){a/=p;k++;}while(b%p===0n){b/=p;k++;}
  let b0=2n<<BigInt(2*i);if(k%2)z|=b0;if(!sq[i].has(Number(a%p*b%p)))z|=b0<<1n;
 }return z;}
 function key([n,d]){let res=0n;for(let j=0;j<2;j++){let a=n-d*E[j],b=d;if(!a){a=(E[j]-E[(j+1)%3])*(E[j]-E[(j+2)%3]);b=1n;}res|=val(a,b)<<BigInt(j*(pr.length*2+1));}return res;}
 const piv=new Map,bs=[];const all=[...E.map(t=>[t,1n]),...curve.generators];for(let i=0;i<all.length;i++){let s=key(all[i]),t=s;while(t){const k=t.toString(2).length-1;if(!piv.has(k)){piv.set(k,t);bs.push([i,String(s)]);break;}t^=piv.get(k);}}
 return {rankLower:piv.size-2,basis:bs};}


function rankCheck(curve,rootDiv=1n){
 const es=curve.roots.map(e=>(e-curve.roots[0])/rootDiv),E=es.map(x=>[x,1n]);const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const q=a%b;a=b;b=q;}return a;};
 function rat(n,d){const g=gcd(n,d);return[n/g,d/g];}const points=curve.marks.map(([n,d])=>rat(n-curve.roots[0]*d,d*rootDiv));
 function factor(n){const ops=[];for(let p=2n;p*p<=n;p=p===2n?3n:p+2n){if(n%p)continue;ops.push(p);while(n%p===0n)n/=p;}if(n>1n)ops.push(n);return ops;}
 const fs=[...new Set([...factor(es[1]),...factor(es[2]),...factor(es[2]-es[1])])].sort((a,b)=>a<b?-1:1),piv=new Map(),basis=[];
 function reduce(n,d){let mask=0n,b=1n;if(n<0n){mask=1n;n=-n;}for(const p of fs){b*=2n;while(n%p===0n){n/=p;mask^=b;}while(d%p===0n){d/=p;mask^=b;}}return mask;}
 function key([n,d]){let M=0n;for(let i=0;i<2;i++){let u=n-d*es[i],v=d;if(!u){u=(es[i]-es[(i+1)%3])*(es[i]-es[(i+2)%3]);v=1n;}const q=reduce(u,v);M|=q<<BigInt(i*(fs.length+1));}return M;}
 function accept(P){const k=key(P);let m=k;while(m){const j=m.toString(2).length-1;if(!piv.has(j)){piv.set(j,m);basis.push([P.map(String),String(k)]);return;}m^=piv.get(j);}}
 E.forEach(accept);points.sort(([a,b],[c,d])=>Math.max(a.toString().length,b.toString().length)-Math.max(c.toString().length,d.toString().length)).forEach(accept);
 return {roots:es.map(String),primes:fs.map(String),basis,dim:basis.length,rankLower:basis.length-2};
}

function chartLattice(ratio,p0,q0,models,radius){
 const [a0,b0,c0]=ratio.map(BigInt),S=[-a0,b0,c0],p=BigInt(p0),q=BigInt(q0),p2=p*p,q2=q*q,tr=S[0]*S[1]*S[2],Qraw=tr*tr*p**6n-q**6n;if(!Qraw)return null;
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
 function rat(n,d=1n){if(!d)throw Error("rational denominator");if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return[n/g,d/g];}
 const add=([a,b],[c,d])=>rat(a*d+b*c,b*d),sub=([a,b],[c,d])=>rat(a*d-b*c,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c),sq=t=>mul(t,t),neg=([a,b])=>[-a,b],eq=([a,b],[c,d])=>a===c&&b===d;
 const D=S.map((v,i)=>{const n=S[(i+1)%3],o=S[(i+2)%3];return v*(q2*q2+v*n*p2*q2+v*n*n*o*p2*p2);}),g=D.reduce(gcd),abc=D.map(x=>x/g);
 if(abc.includes(0n)||new Set(abc).size<3)return null;
 const es=[-abc[0]*abc[1],-abc[1]*abc[2],-abc[2]*abc[0]].sort((a,b)=>a<b?-1:1),E=es.map(v=>rat(v)),AA=rat(-es.reduce((a,b)=>a+b)),BB=rat(es[0]*es[1]+es[1]*es[2]+es[2]*es[0]),zero=rat(0n);
 function isq(n){if(n<0n)return null;if(n<2n)return n;let t=1n<<BigInt((n.toString(2).length+1)>>1);while(true){let x=(t+n/t)>>1n;if(x>=t)return t*t===n?t:null;t=x;}}
 function rt([a,b]){const x=isq(a),y=isq(b);return x===null||y===null?null:rat(x,y);}
 function point(x){const h=E.map(e=>sub(x,e)).reduce(mul),y=rt(h);if(y===null)throw Error("published point formula failed "+ratio+" "+p+"/"+q);return[x,y];}
 function plus(P,Q){if(!P)return Q;if(!Q)return P;const [x,y]=P,[u,v]=Q;let m;
  if(eq(x,u)){if(add(y,v)[0]===0n)return null;m=div(add(add(mul(rat(3n),sq(x)),mul(rat(2n),mul(AA,x))),BB),mul(rat(2n),y));}else m=div(sub(v,y),sub(u,x));
  const t=sub(sub(sub(sq(m),AA),x),u);return[t,sub(mul(m,sub(x,t)),y)];
 }
 const xx=[zero,sq(rat(Qraw,2n*p*q*g)),...abc.map((x,i)=>{const j=(i+1)%3,k=(i+2)%3;return sub(rat(q2*abc[j]*(abc[k]-abc[j]),p2*S[j]*S[k]),rat(x*abc[j]));})],generators=xx.map(point);
 const sg=generators[1],rr=E.map(e=>rt(sub(sg[0],e)));if(rr.some(x=>x===null))throw Error("Diophantine half failed");
 let h0=null;for(let mask=0;mask<8;mask++){const R=rr.map((a,i)=>mask&(1<<i)?neg(a):a);if(!eq(R.reduce(mul),neg(sg[1])))continue;
  const T=add(add(mul(R[0],R[1]),mul(R[1],R[2])),mul(R[2],R[0])),X=add(sg[0],T),Y=sub(neg(sg[1]),mul(R.reduce(add),T));const c=plus([X,Y],[X,Y]);if(!c||!eq(c[0],sg[0]))throw Error("half verification");h0=[X,Y];break;
 }if(h0)generators.push(h0);
 const ts=E.map(e=>[e,zero]), opp=P=>P?[P[0],neg(P[1])]:null;
 const G=[generators[0],generators[2],generators[3],generators[4],h0];
 let sqBase=gcd(es[1]-es[0],es[2]-es[0]);function hscore(P){if(!P)return 0;const x=div(sub(P[0],E[0]),rat(sqBase));return Math.max(x[0].toString(2).length,x[1].toString(2).length);}
 let changed=0;
 for(let pass=0;pass<12;pass++){let improve=0;for(let i=0;i<5;i++){
  const set=[G[i]];for(let j=0;j<5;j++)if(j!==i){set.push(plus(G[i],G[j]),plus(G[i],opp(G[j])));}
  let best=G[i],score=hscore(best);for(let P of set)for(let T of [null,...ts]){let u=plus(P,T);if(!u)continue;const s=hscore(u);if(s<score){score=s;best=u;}}
  if(best!==G[i]){G[i]=best;improve++;changed++;}
 }if(!improve)break;}
 const normalized=models.map(M=>{let [n,d]=M.origin.map(BigInt),dd=es.map(e=>n-e*d);let step=dd.reduce((a,b)=>a/gcd(a,b)*b);
 return {n,d,step,coeff:dd.map(x=>step/x),xs:new Set(M.known),orig:M};});
 const powers=G.map(g=>{let a=[null];for(let i=1;i<=radius;i++)a.push(plus(a[i-1],g));return a;});
 let words=0,checks=0;function check(x){checks++;for(const M of normalized){if(M.d%x[1])continue;const h=M.d/x[1]*x[0]-M.n;if(h<=0n||h%M.step)continue;const z=h/M.step,y=isq(M.coeff.reduce((p,c)=>p*(1n+c*z),1n));if(y===null)throw Error("bad integer mark");M.xs.add(String(z));}}
 function rec(i,rem,P,started){if(i===5){if(!P||!started)return;words++;check(P[0]);
 for(let k=0;k<3;k++){const der=sub(P[0],E[k]);if(!der[0])continue;const v=add(E[k],div(rat((es[k]-es[(k+1)%3])*(es[k]-es[(k+2)%3])),der));check(v);}return;}
 for(let n=(started?-rem:0);n<=rem;n++){const a=n<0?opp(powers[i][-n]):powers[i][n];rec(i+1,rem-Math.abs(n),plus(P,a),started||n!==0);}}
 rec(0,radius,null,false);return {ratio,p0,q0,radius,words,checks,reductions:changed,heightBits:G.map(hscore),models:normalized.map(M=>({abc:M.coeff.map(String),known:M.orig.known,inputs:[...M.xs]}))};
}

module.exports={ratios,chooseScales,cubicPool,arbitraryOrigins,smallModels,lokal,rankCheck,chartLattice};
