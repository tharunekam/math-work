function harmonicCF(c,logBound,range,termCap=4000000,minExclusive=0n){
 const {a:an,b:bn,c:cn}=c,A=BigInt(an),B=BigInt(bn),C=BigInt(cn),d=bn-an,dB=BigInt(d),N=dB*dB,limit=10n**BigInt(logBound),umax=2n*A*B*limit+A+B;
 const fact=n=>{let ret=[];for(let p=2;p*p<=n;p+=p===2?1:2){let v=0;while(n%p===0){n/=p;++v}if(v)ret.push([p,v]);}if(n>1)ret.push([n,1]);return ret};
 const fac=fact(d),pr=[...new Set([...fact(cn-an),...fact(cn-bn)].map(u=>u[0]))].sort((a,b)=>a-b);
 const classes=[1n];for(const pp of pr)classes.push(...classes.map(x=>x*BigInt(pp)));
 const br=[{g:1n,fac:[]}];for(const [pn,e] of fac){const p=BigInt(pn),before=br.splice(0);for(const row of before)for(let k=0;k<=e;k++){let ee=2*(e-k);br.push({g:row.g*p**BigInt(k),fac:ee?[...row.fac,[pn,ee]]:row.fac});}}
 const divN=[1n];for(const [pn,e] of fac){const base=divN.slice();for(let j=1;j<=2*e;j++)divN.push(...base.map(t=>t*BigInt(pn)**BigInt(j)));}
 const mod=(x,m)=>(x%m+m)%m;const fd=(x,y)=>{let k=x/y;return x%y&&((x<0n)!==(y<0n))?k-1n:k;};
 const inv=(a,m)=>{let b=m,s=1n,t=0n;while(b){const k=a/b;[a,b]=[b,a-k*b];[s,t]=[t,s-k*t];}if(a!==1n)throw Error("CRT gcd");return mod(s,m);};
 const sqrt=n=>{if(n<0n)throw Error("negative");if(n<2n)return n;let g=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(g+n/g)/2n;if(h>=g)return g;g=h;}};
 const ans={chart:[an,bn,cn],pr,logBound,totalClasses:classes.length,classStart:range[0],classEnd:Math.min(classes.length,range[1]),complete:true,primitiveRoots:0,cfTerms:0,normHits:0,squareD:0,marks:[]};let marks=new Map();
 function accept(U,delta){if(U<=A+B||U>umax||(U-A-B)%(2n*A*B))return;
  const x=(U-A-B)/(2n*A*B);if(x<=minExclusive)return;const w=1n+C*x;if(w%delta)return;const w1=w/delta;if(sqrt(w1)**2n!==w1)return;
  const F=(1n+A*x)*(1n+B*x)*w,y=sqrt(F);if(y*y!==F)return;marks.set(String(x),String(y));}
 for(let idx=ans.classStart;idx<ans.classEnd;idx++){const delta=classes[idx],D=A*B*delta,h=sqrt(D);
  if(h*h===D){ans.squareD++;for(const f of divN){const k=N/f;if(f>=k||(k-f)%(2n*h)||(f+k)%2n)continue;ans.normHits++;accept((k+f)/2n,delta);}continue;}
  const vMax=sqrt((umax*umax-N)/D),powerCache=new Map();
  function roots(pn,e){const name=pn+"_"+e;if(powerCache.has(name))return powerCache.get(name);const p=BigInt(pn),small=e>1?roots(pn,e-1):[0n],prev=p**BigInt(e-1),now=prev*p,dr=mod(D,now),out=[];
   for(let root of small)for(let j=0n;j<p;j++){const u=root+prev*j;if(u*u%now===dr)out.push(u);}powerCache.set(name,out);return out;}
  for(const row of br){const g=row.g,vm=vMax/g;if(vm<1n)continue;let R=[0n],m=1n;
   for(const [pn,e] of row.fac){const hmod=BigInt(pn)**BigInt(e),rs=roots(pn,e);if(!rs.length){R=[];break;}
    const mi=inv(m,hmod),Z=[];for(let a of R)for(let b of rs)Z.push(a+m*mod((b-a)*mi,hmod));R=Z;m*=hmod;}
   if(!R.length)continue;const M=N/(g*g);if(M!==m)throw Error("coverage");ans.primitiveRoots+=R.length;
   for(let z of R){if(mod(z*z-D,M)!==0n)throw Error("bad root");let P=-z,Q=M,pi=0n,pj=1n,qi=1n,qj=0n;
    for(;;){let a=fd(P+h+(Q<0n?1n:0n),Q),p=a*pj+pi,q=a*qj+qi;if(q>vm)break;
     if(++ans.cfTerms>termCap){ans.complete=false;ans.interruptedClass=idx;ans.marks=[...marks];return ans;}
     const pnext=a*Q-P;if((D-pnext*pnext)%Q)throw Error("bad CF denominator");const qnext=(D-pnext*pnext)/Q;
     if(qnext===1n||qnext===-1n){const u=M*p+z*q;if(u>0n&&u*u-D*q*q===M){ans.normHits++;accept(g*u,delta);}}
     P=pnext;Q=qnext;if(!Q)throw Error("square D");[pi,pj]=[pj,p];[qi,qj]=[qj,q];}
   }
  }
 }
 ans.marks=[...marks].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);return ans;
}
module.exports=harmonicCF;
