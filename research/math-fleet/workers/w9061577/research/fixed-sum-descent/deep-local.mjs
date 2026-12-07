// Node.js 18+. Local obstruction search for the primitive binary quartics at j=18 and j=19.
// A negative result exhausts both affine charts to the displayed precision.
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

const cases=[
 [18,[52,112,168,-2456,-1367],6,[4,36,324,2916]],
 [19,[6052,-1968,18972,-55656,-423],1,[361,12996,29241,130321,4691556,10556001]]
];
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];
for(const [j,F,lambda,rhs] of cases)for(const h of rhs){
 const results=primes.map(p=>({p,...fiberQuartic(8782,j,F,lambda,h,p)}));
 console.log(JSON.stringify({j,rhs:h,excluded:results.filter(r=>r.ok===false),unfinished:results.filter(r=>r.ok===null)}));
}
