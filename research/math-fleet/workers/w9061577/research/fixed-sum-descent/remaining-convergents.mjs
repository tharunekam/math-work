import {verifyCovariants} from './covariants.mjs';

function fiberQuartic(n,jj,FL,lam,w,p0,limit=2e6){
 const j=BigInt(jj),F=FL.map(BigInt),[a,b,c,d,e]=F,p=BigInt(p0),L=BigInt(lam)**2n,H=BigInt(w),v=x=>{if(x===0n)return 1000;let o=0;while(x%p===0n){x/=p;o++}return o};
 const G=[8n*a*c-3n*b*b,24n*a*d-4n*b*c,48n*a*e+6n*b*d-4n*c*c,24n*b*e-4n*c*d,8n*c*e-3n*d*d].map(i=>-L*i);
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);const common=G.reduce(gcd,48n),B=48n/common;for(let i=0;i<5;i++)G[i]/=common;
 const q=v(H),vB=v(B),vj=v(6n*j),kmax=Math.max(q+(p0===2?4:1),q+vB+2*vj+(p0===2?1:0),1);
 const evaluate=(a,x)=>a.reduce((u,t)=>u*x+t,0n);
 const pows=[1n];for(let i=1;i<=kmax;i++)pows.push(pows.at(-1)*p);
 const rem=(x,m)=>(x%m+m)%m;
 const inv=(a,m)=>{let t=0n,s=1n,r=m,z=rem(a,m);while(z){let h=r/z;[r,z]=[z,r-h*z];[t,s]=[s,t-h*s];}if(r!==1n)throw Error("nonunit");return rem(t,m)};
 const gm=p0===2?16n:p;const fourth=new Set();for(let i=1n;i<gm;i++)if(i%p)fourth.add(i**4n%gm);
 let tested=0,undecided=false;const desc=(f,g,x,level)=>{if(++tested>limit){undecided=true;return null}const fq=evaluate(f,x),gq=evaluate(g,x);const m=pows[level];const o=v(fq);
 if(Math.min(o,level)!==Math.min(q,level))return null;
 const req=q+vB+vj; if(gq%pows[Math.min(req,level)]!==0n)return null;
 if(level>=q+(p0===2?4:1)&&!fourth.has(rem((H/pows[q])*inv(fq/pows[q],gm),gm)))return null;
 if(level>req){const prec=level-req,mz=pows[prec],d0=(-6n*j*B*fq)/pows[req],z=rem((gq/pows[req])*inv(d0,mz),mz);
 if(p0===2&&z%2n===0n)return null;
 const num=24n*BigInt(n)-2n*j**3n+2n*j-z**3n+z;
 if(num%pows[Math.min(prec,vj)]!==0n)return null;
 if(p0===2&&prec>vj){const qr=rem((num/pows[vj])*inv((6n*j)/pows[vj],2n),2n);if(qr===rem(j,2n))return null;}
 }
 if(level===kmax)return x.toString();
 for(let t=0n;t<p;t++){const b=desc(f,g,x+t*m,level+1);if(b!==null||undecided)return b;}
 return null};
 for(let u=0n;u<p;u++){const r=desc(F,G,u,1);if(r!==null)return{ok:true,chart:"finite",t:r,precision:kmax,visits:tested};if(undecided)break;}
 if(!undecided){const r=desc([...F].reverse(),[...G].reverse(),0n,1);if(r!==null)return{ok:true,chart:"infinite",t:r,precision:kmax,visits:tested};}
 return{ok:undecided?null:false,precision:kmax,visits:tested}
}

function certifyRegions(F,h,rootFloors,G){
  F=F.map(BigInt);G=G.map(BigInt);h=BigInt(h);
  const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n));
  const mul=(a,b)=>a.reduce((acc,v,i)=>add(acc,[...Array(i).fill(0n),...b.map(w=>w*v)]),[]);
  const pow=(p,n)=>Array.from({length:n}).reduce(v=>mul(v,p),[1n]);
  const affine=(f,r,s,u,v)=>f.reduce((acc,c,i)=>add(acc,mul(pow([r,s],f.length-1-i),pow([u,v],i)).map(z=>z*c)),[]);
  const signed=(a,b)=>a.every((z,i)=>z>b[i])||a.every((z,i)=>z < -b[i]);
  const nonneg=a=>a[0]>0n&&a.every(x=>x>=0n);
  const lower=(f,l,r,margin)=>{
    const z=affine(f,BigInt(l),BigInt(r),1n,1n),w=pow([1n,1n],f.length-1).map(x=>x*margin);
    return signed(z,w);
  };
  const outside=(x,dir)=>{const z=affine(F,BigInt(x),BigInt(dir),1n,0n);return nonneg([z[0]-h,...z.slice(1)])||nonneg(z.map(v=>-v));};
  const dF=F.slice(0,4).map((v,i)=>v*BigInt(4-i));
  const value=(f,x)=>f.reduce((v,c)=>v*BigInt(x)+c,0n);
  const l=-20,r=6;
  if(!outside(l,-1)||!outside(r,1))throw Error("failed outer bounds");
  for(let i=l;i<r;i++){
    if(rootFloors.includes(i)){
      if(value(F,i)*value(F,i+1)>=0n||!lower(dF,i,i+1,1n)||!lower(G,i,i+1,1n))throw Error("failed root interval "+i);
    }else if(!lower(F,i,i+1,1n))throw Error("failed root-free interval "+i);
  }
  return [l,r];
}

function quarticConvergents(F0,a0,H,rhs){const F=F0.map(BigInt),evaluate=(u,t)=>u.reduce((c,k)=>c*t+k,0n);
 const B=(n,k)=>BigInt([[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1]][n][k]);
 const step=(f,a)=>{const out=[];for(let k=0;k<=4;k++){let s=0n;for(let j=k;j<=4;j++)s+=f[4-j]*B(j,k)*a**BigInt(j-k);out.push(s);}return out;};
 let p1=1n,p0=0n,q1=0n,q0=1n,c=F,n=0,largest=0n,close=null,found=[];
 let a=BigInt(a0),target=new Set(rhs.map(String));
 while(true){const s=a*p1+p0,t=a*q1+q0;if(t>H)break;const h=evaluate(c,a);
 if(h>0n&&(close===null||h<close))close=h;if(target.has(String(h)))found.push([s.toString(),t.toString(),h.toString()]);
 [p0,p1,q0,q1]=[p1,s,q1,t];n++;if(a>largest)largest=a;c=step(c,a);
 const sign=evaluate(c,1n)>0n;let lo=1n,hi=2n;while((evaluate(c,hi)>0n)===sign){lo=hi;hi*=2n;}while(lo+1n<hi){const m=(lo+hi)/2n;if((evaluate(c,m)>0n)===sign)lo=m;else hi=m;}a=lo;
 }
 return{a0,convergents:n,largestPartial:largest.toString(),smallestPositive:close.toString(),found};
}

const height=10n**1500n;
const cases=[
  {j:43,F:[3601,52628,-4926,5612,20017],allRhs:[1,36,81,7396,16641,599076,3418801,123076836,276922881],lambda:1,roots:[-15,-1],irreducibilityPrime:5,expected:16641},
  {j:-54,F:[-20,8,24,1292,-127],allRhs:[1],lambda:18,roots:[0,4],irreducibilityPrime:3,expected:1}
];
const report=[];
for(const c of cases){
  const {j,F,allRhs,lambda,roots,irreducibilityPrime:p,expected:h}=c;
  const {G,B}=verifyCovariants(8782,j,F);
  if(B!=='1'||!F[0]||F[0]%p===0||Array.from({length:p},(_,x)=>F.reduce((z,a)=>(z*x+a)%p,0)).includes(0))throw Error('potential rational root');
  const tests=allRhs.map(value=>({value,checks:[2,3,43].map(q=>[q,fiberQuartic(8782,j,F,lambda,value,q)])}));
  const remain=tests.filter(t=>t.checks.every(([,r])=>r.ok!==false)).map(t=>t.value);
  if(remain.length!==1||remain[0]!==h)throw Error('unexpected targets');
  const [left,right]=certifyRegions(F,h,roots,G);
  let small=0,pairs=0;const bf=F.map(BigInt);
  for(let t=1n;t<=200n;t++){const coeff=bf.map((v,i)=>v*t**BigInt(i));
    for(let s=BigInt(left)*t;s<=BigInt(right)*t;s++){pairs++;if(coeff.reduce((z,v)=>z*s+v,0n)===BigInt(h))small++;}
  }
  if(small!==0||BigInt(F[0])===BigInt(h))throw Error('small witness');
  const cf=roots.map(root=>quarticConvergents(F,root,height,[h]));
  if(cf.some(r=>r.found.length!==0))throw Error('large witness');
  report.push({j,F,G,B,tests,rootIntervals:roots.map(i=>[i,i+1]),noRationalRootPrime:p,smallPairs:pairs,smallHits:small,maxCFDenominator:'10^1500',convergents:cf,coordinateLowerBound:'10^'+(6000-String(Math.abs(6*j*h)).length)});
}
console.log(JSON.stringify(report,null,2));
