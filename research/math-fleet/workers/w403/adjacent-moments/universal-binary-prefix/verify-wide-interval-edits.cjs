'use strict';

function rawBase(R){
 const D=6*R,m=(1n<<BigInt(D))-1n,t=[1n,0n,0n,0n,0n,0n],s=[...t];
 function ins(a,e){for(let j=5;j>0;j--)a[j]=(a[j]+(a[j-1]<<BigInt(e)))&m;}
 function val(a,d){let v=0n,f=1n;for(let j=0;j<6;j++){v+=f*a[j];f*=BigInt(d+j);}return v&m;}
 for(let e=R;e<=4*R;e++)ins(t,e);
 const target=val(t,3),b=new Uint8Array(D);for(let e=R;e<D;e++){if(((target-val(s,1))>>BigInt(e))&1n){ins(s,e);b[e]=1;}}return b;
}

function fitWords(){
 let phases=[];
 for(let r=0;r<60;r++){let R=600+r,b=rawBase(R),pt=[];
  for(let k=1;k<6;k++){let uBest=R,vBest=0;const a=k*R;
   for(let v=1;v<=120;v++){let u=0;for(let i=v;i<R;i++)if(b[a+i]!==b[a+i-v])u=i-v+1;
    if(u+3*v<=R&&(u+v<uBest+vBest||!vBest)){uBest=u;vBest=v;}}
   if(!vBest)throw Error('no repeat');pt.push({u:uBest,v:vBest,ds:Array.from(b.slice(a,a+uBest+vBest))});
  }phases.push(pt);
 }return phases;
}
function phaseBits(R,pt){
 const D=6*R,b=new Uint8Array(D);
 if(R<75)return rawBase(R);
 for(let k=1;k<=5;k++){let {u,v,ds}=pt[k-1];for(let i=0;i<R;i++)b[k*R+i]=ds[i<u?i:u+(i-u)%v];}
 return b;
}

function checkSymbolicPeriodGuesses(R,ps){
 const M=1n<<BigInt(R),cut=M**6n-1n,N=(1n<<BigInt(6*R))-1n;
 if(cut!==N)throw Error('mask');
 function wPow(t,j){
  const {u,v,ds}=t,h=BigInt(j);let head=0n,cycle=0n,tail=0n;
  for(let i=0;i<Math.min(R,u);i++)if(ds[i])head+=1n<<(h*BigInt(i));
  if(R<=u)return head;let n=Math.floor((R-u)/v),r=(R-u)%v;
  for(let i=0;i<v;i++)if(ds[u+i]){cycle+=1n<<(h*BigInt(i));if(i<r)tail+=1n<<(h*BigInt(i));}
  const step=1n<<(h*BigInt(v)),whole=(1n<<(h*BigInt(n*v)));
  return head+((cycle*((whole-1n)/(step-1n))+tail*whole)<<(h*BigInt(u)));
 }
 function normalized(P,d){
  const ff=[1n];let total=1n;
  for(let k=1;k<=5;k++){let v=0n,f=1n;for(let j=1;j<=k;j++){v+=(j%2?f:-f)*P[j]*ff[k-j];f*=BigInt(k-j);}ff.push(v&N);total+=(d===1?1n:BigInt((k+1)*(k+2)/2))*ff[k];}return total&N;
 }
 let sp=[0n],tp=[0n];for(let j=1;j<=5;j++){
  let v=0n;for(let k=1;k<=5&&k*j<6;k++){v+=wPow(ps[k-1],j)<<BigInt(k*j*R);}sp[j]=v&N;
  const pow=1n<<BigInt(j);tp[j]=(((1n<<BigInt(j*(3*R+1)))-1n)/(pow-1n) << BigInt(j*R))&N;
 }
 if(normalized(sp,1)!==normalized(tp,3))throw Error('uncertified prefix R='+R);
}

function certPhaseCells(phases){
 const abs=n=>n<0n?-n:n;function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
 function f(n,d=1n){if(d<0n){n=-n;d=-d;}const h=gcd(n,d);return [n/h,d/h];}
 const add=(x,y)=>f(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),mul=(x,y)=>f(x[0]*y[0],x[1]*y[1]),z=f(0n),one=f(1n),zero=()=>Array(6).fill(z);
 function push(p,k,x){if(k<6)p[k]=add(p[k],x);}
 function ix(a,b){let v=zero();for(let i=0;i<6;i++)for(let j=0;i+j<6;j++)push(v,i+j,mul(a[i],b[j]));return v;}
 function norm(P,d){const F=[],ret=zero();F[0]=zero();F[0][0]=one;ret[0]=one;
  for(let k=1;k<6;k++){let a=zero(),t=1n;for(let i=1;i<=k;i++){let u=ix(P[i],F[k-i]),n=f(i%2?t:-t);
   for(let j=0;j<6;j++)push(a,j,mul(n,u[j]));t*=BigInt(k-i);}
   F[k]=a;let w=f(d===1?1n:BigInt((k+1)*(k+2)/2));for(let j=0;j<6;j++)push(ret,j,mul(w,a[j]));
  }return ret;
 }
 const minima=[Array(3).fill(null),Array(3).fill(null)],maxMid=[0,0],maxHi=[0,0];let polynomialCoefficients=0;
 for(let r=0;r<60;r++){
  const ps=phases[r],sp=[zero()],tp=[zero()];let maxTransient=0;
  for(let j=1;j<6;j++){sp.push(zero());tp.push(zero());
   const jd=BigInt(j),b=1n<<jd;push(tp[j],j,f(-1n,b-1n));push(tp[j],4*j,f(b,b-1n));
   for(let k=1;k<6;k++){
    const {u,v,ds}=ps[k-1];if(60%v)throw Error('phase period');maxTransient=Math.max(maxTransient,u);
    const s=((r-u)%v+v)%v,V=(1n<<BigInt(j*v))-1n,U=1n<<BigInt(j*u),S=1n<<BigInt(j*s);
    let head=0n,cyc=0n,rem=0n;
    for(let i=0;i<u;i++)if(ds[i])head+=1n<<BigInt(i*j);
    for(let i=0;i<v;i++)if(ds[u+i]){cyc+=1n<<BigInt(i*j);if(i<s)rem+=1n<<BigInt(i*j);}
    const x=f(head*V-U*cyc,V),y=f(cyc+V*rem,S*V);if(!(x[1]&1n)||!(y[1]&1n))throw Error('even rational');
    push(sp[j],k*j,x);push(sp[j],(k+1)*j,y);
   }
  }
  if(maxTransient>75)throw Error('preperiod');
  const lhs=norm(sp,1),rhs=norm(tp,3);for(let j=0;j<6;j++){if(lhs[j][0]*rhs[j][1]!==lhs[j][1]*rhs[j][0])throw Error('polynomial mismatch '+[r,j]);polynomialCoefficients++;}
  for(let k=2;k<=5;k++){const {u,v,ds}=ps[k-1],cyc=ds.slice(u);if(!cyc.includes(0)||!cyc.includes(1))throw Error('constant cycle');
   const c=[0,0],mx=[0,0];for(const b of ds.concat(cyc)){c[b]++;c[1-b]=0;mx[b]=Math.max(mx[b],c[b]);}
   for(let i=0;i<2;i++){if(k<=3)maxMid[i]=Math.max(maxMid[i],mx[i]);if(k>=3)maxHi[i]=Math.max(maxHi[i],mx[i]);}
  }
  const s=75+(r-75+120)%60,vals=[[],[]];
  for(const R of [s,s+60,s+120]){let a4=0,a6=0;
   for(let k=1;k<6;k++){const {u,v,ds}=ps[k-1];for(let i=0;i<R;i++){if(ds[i<u?i:u+(i-u)%v]){a6+=k*R+i;if(k<=3)a4+=k*R+i;}}}
   vals[0].push(2*(a6-areaRange(R,4*R))-3*R*R+10*R);vals[1].push(2*a4-9*R*R+20*R);
  }
  for(let k=0;k<2;k++){let x=vals[k];[x[0],x[1]-x[0],x[2]-2*x[1]+x[0]].forEach((v,i)=>{if(v<0)throw Error('negative area coefficient');minima[k][i]=minima[k][i]===null?v:Math.min(minima[k][i],v);});}
 }
 if(maxMid.join()!=='2,5'||maxHi.join()!=='9,10')throw Error('run bound');return {period:60,polynomialCongruenceCoefficients:polynomialCoefficients,minimumCertifiedR:75,areaCoefficientMinima:minima,middleRuns:maxMid,outerRuns:maxHi};
}

function areaRange(R,U){return (R+U)*(U-R+1)/2;}
function ceilLg(x){return 32-Math.clz32(x-1);}
function trueOrdinary(ex){
 function moment(d,es){let f=1n,v=0n;for(let i=0;i<es.length;i++){v+=f*es[i];f*=BigInt(d+i);}return v;}
 function insert(a,e){a.push(0n);for(let j=a.length-1;j>0;j--)a[j]+=a[j-1]<<BigInt(e);}
 const es=[1n];for(const e of ex)insert(es,e);const N=moment(3,es),os=[1n];let v=1n,min=-1,t=0;
 while(v<N){const a=N-v;const p=(a&-a).toString(2).length-1;if(p<=min)throw Error('true greedy order');min=p;v+=(1n<<BigInt(p))*moment(2,os);insert(os,p);t++;}
 if(v===N)throw Error('literal collision '+JSON.stringify(ex));return t;
}
function addOne(bits,pos,sign){
 while(pos<bits.length){const old=bits[pos];if(sign>0){bits[pos]=1-old;if(!old)break;}else{bits[pos]=1-old;if(old)break;}pos++;}
}
function makeView(bits,D,R){
 const w=bits.slice(0,D),base=bits.slice(0,D);
 for(const [o,s] of [[0,-1],[1,-1],[R+1,-1],[R+2,-1],[2*R+2,1],[2*R+3,1]])addOne(w,4*R+1+o,s);
 const next0=new Int32Array(D+1),next1=new Int32Array(D+1);next1[D]=next0[D]=D;let area=0,count=0,baseC=0,baseA=0;
 for(let i=D-1;i>=0;i--){next0[i]=w[i]?next0[i+1]:i;next1[i]=w[i]?i:next1[i+1];count+=w[i];area+=w[i]*i;baseC+=base[i];baseA+=base[i]*i;}
 return {D,w,next0,next1,area,count,baseC,baseA};
}
const bins=(a,b)=> (a+b-1)*(b-a)/2;
function exactEditedStats(v,R,U){
 const {D,w,next0,next1}=v;let c=0,p=0,count=v.count,area=v.area;
 function plain(k){
  if(c===0)return;
  const j=Math.min(c>0?next0[p]:next1[p],k);
  count-=c*(j-p);area-=c*bins(p,j);
  if(j<k){count+=c;area+=c*j;c=0;}
 }
 function atom(i,sign){
  if(i>=D)return;
  plain(i);const n=w[i]+sign+c,newbit=((n%2)+2)%2;
  c=(n-newbit)/2;count+=newbit-w[i];area+=(newbit-w[i])*i;p=i+1;
 }
 const t=U+1;atom(t,1);atom(t+1,1);atom(t+R+1,1);atom(t+R+2,1);atom(t+2*R+2,-1);atom(t+2*R+3,-1);plain(D);return [count,area];
}
function verifyAllWidths(first,last){
 const phases=storedPhases,counts={first,last,wholeWidths:0,endpointPairs:0,elementary:0,uniformArea:0,sparseArea:0,fullGreedy:0,fullGreedySteps:0,maxFallbackR:0,minimumSparseSlack:null},fallback=[];
 for(let R=first;R<=last;R++){counts.wholeWidths++;const upper=Math.floor(13*R/3),direct=(U)=>{const steps=trueOrdinary(Array.from({length:U-R+1},(_,i)=>i+R));counts.fullGreedy++;counts.fullGreedySteps+=steps;counts.maxFallbackR=Math.max(counts.maxFallbackR,R);fallback.push([R,U,steps]);};
  if(R===1){for(let U=1;U<=upper;U++){counts.endpointPairs++;direct(U);}continue;}
  counts.endpointPairs+=upper-R+1;
  if(R>=8)counts.elementary+=R;else for(let U=R;U<2*R;U++)direct(U);
  const bit=phaseBits(R,phases[R%60]),w4=makeView(bit,4*R,R),w6=makeView(bit,6*R,R);
  for(const [a,b,wv,loss] of [[2*R,3*R-1,w4,96],[3*R,4*R-1,w6,130],[4*R,upper,w6,88]]){
   if(b<a)continue;const nb=b-R+1,minC=wv.baseC-loss,maxA=areaRange(R,b),l=ceilLg(nb+2);
   const provable= R>=75 && wv.baseA-loss*wv.D>=maxA+Math.max(0,nb+2-minC)*l;
   if(provable){counts.uniformArea+=b-a+1;continue;}
   for(let U=a;U<=b;U++){const n=U-R+1,s=exactEditedStats(wv,R,U),slack=s[1]-areaRange(R,U)-Math.max(0,n+2-s[0])*ceilLg(n+2);
    if(slack>=0){counts.sparseArea++;counts.minimumSparseSlack=counts.minimumSparseSlack===null?slack:Math.min(counts.minimumSparseSlack,slack);}
    else direct(U);}
  }
 }
 if(counts.elementary+counts.uniformArea+counts.sparseArea+counts.fullGreedy!==counts.endpointPairs)throw Error('partition');
 return {counts,fallback};
}

function rawMomentPrefix(R,ex,D=6*R){
 const m=(1n<<BigInt(D))-1n,t=[1n,0n,0n,0n,0n,0n],s=[...t];function ins(a,e){for(let j=5;j>0;j--)a[j]=(a[j]+(a[j-1]<<BigInt(e)))&m;}
 function value(d,a){let z=0n,f=1n;for(let j=0;j<6;j++){z+=f*a[j];f*=BigInt(d+j);}return z&m;}
 for(const x of ex)ins(t,x);const target=value(3,t);let result=0n;
 for(let e=R;e<D;e++){if(((target-value(1,s))>>BigInt(e))&1n){result+=1n<<BigInt(e);ins(s,e);}}
 if(value(1,s)!==target)throw Error('raw prefix');return result;
}
function localAudits(){
 let endpoints=0,edits=0,carryPairs=0,totalHamming=0,seed=0x73ea99a;
 const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
 for(let R=2;R<=35;R++){const M=1n<<BigInt(R),C=3n+6n*M-12n*M*M;
  const base=Array.from({length:3*R+1},(_,i)=>i+R),bm=rawMomentPrefix(R,base),b=rawBase(R),v4=makeView(b,4*R,R),v6=makeView(b,6*R,R);
  for(let U=2*R;U<=5*R;U++){const H=(U<3*R?2:3)*R,D=2*H,mask=(1n<<BigInt(D))-1n;
    const t=Array.from({length:U-R+1},(_,i)=>i+R),expect=rawMomentPrefix(R,t,D),arith=(bm+C*((1n<<BigInt(U+1))-(1n<<BigInt(4*R+1))))&mask;
    if(arith!==expect)throw Error('interval multiplier');
    const [c,a]=exactEditedStats(H===2*R?v4:v6,R,U);let cc=0,aa=0;for(let i=R;i<D;i++)if((expect>>BigInt(i))&1n){cc++;aa+=i;}
    if(a!==aa||c!==cc)throw Error('sparse oracle');endpoints++;
  }
  for(let j=0;j<32;j++){const H=(j%2?3:2)*R,D=2*H,mask=(1n<<BigInt(D))-1n;
   const set=new Set(base);let delta=0n;for(let k=0;k<=j%11;k++){let e=H+rand(7*R-H+1),s=1n<<BigInt(e);if(set.has(e)){set.delete(e);delta-=s;}else{set.add(e);delta+=s;}}
   if(rawMomentPrefix(R,[...set],D)!==((bm+C*delta)&mask))throw Error('edit multiplier');edits++;}
 }
 for(let d=1;d<=9;d++){const m=1<<d;for(let w=0;w<m;w++){
  let A=0,one=0,last=-1,r=0;for(let i=0;i<d;i++){const b=w>>i&1;r=b===last?r+1:1;last=b;A=Math.max(A,r);if(b)one=Math.max(one,r);}
  for(let i=0;i<d;i++)for(let j=0;j<=i;j++)for(const si of [-1,1])for(const sj of [-1,1]){
   const v=(w+si*(1<<i)+sj*(1<<j))&(m-1);let t=w^v,dt=w&~v,h=0,l=0;while(t){t&=t-1;h++;}while(dt){dt&=dt-1;l++;}
   const p=(si>0?1:0)+(sj>0?1:0);if(h>2*(A+2)||l>p*(one+1)+2-p)throw Error('signed carry');carryPairs++;totalHamming+=h;}
 }}
 return {literalEndpointAndOracleTests:endpoints,literalSignedMultiedits:edits,signedCarryPairs:carryPairs,totalHamming};
}

const storedPhases=fitWords();
function main(){
 const exactPhases=certPhaseCells(storedPhases),independentTests=localAudits();
 for(let R=75;R<=8191;R++)checkSymbolicPeriodGuesses(R,storedPhases[R%60]);
 const finiteCertificate=verifyAllWidths(1,8191);
 return {statement:"all positive R, R<=U<=floor(13R/3), unrestricted finite ordinary S",exactPhases,independentTests,independentFiniteNewtonWidths:8117,finiteCertificate};
}
if(typeof module!=='undefined')module.exports={rawBase,fitWords,certPhaseCells,areaRange};
if(typeof require==='undefined'||require.main===module)console.log(JSON.stringify(main(),null,2));
