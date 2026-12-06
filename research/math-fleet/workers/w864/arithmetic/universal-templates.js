'use strict';

function abs(x) { return x<0n?-x:x; }
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function floorDiv(a,b) {
  if(b<0n) return floorDiv(-a,-b);
  let z=a/b;
  return a%b<0n?z-1n:z;
}
function ceilDiv(a,b) {return -floorDiv(-a,b);}
function mod(a,b) {return a-b*floorDiv(a,b);}
function fourthRoot(n) {
  if(n<2n) return n;
  let u=1n<<BigInt(Math.ceil(n.toString(2).length/4));
  for(;;) {
    const v=(3n*u+n/(u*u*u))/4n;
    if(v>=u) return u;
    u=v;
  }
}
function coefficients(slopes) {
  let c=[1n];
  for(const v of slopes) {
    const d=c.concat(0n);
    for(let i=0;i<c.length;i++) d[i+1]+=BigInt(v)*c[i];
    c=d;
  }
  return c.slice(1).reverse();
}
function positiveFourthPowers(coefs,tmax) {
  const [A,B,C,D]=coefs;
  const g=gcd(B,4n*A),m=4n*A/g,s=B/g;
  const enumError=abs(C*m*m-6n*A*s*s)*m*m+abs(D*m**3n-4n*A*s**3n)*m+A*s**4n;
  const K=ceilDiv((m+s)*m*enumError,4n*fourthRoot(A**3n)*m**4n)+1n;
  const qmax=m*tmax+s,S=16n*qmax*qmax,alpha=fourthRoot(A*S**4n);
  // Convergents of alpha/S, not approximate floating-point convergents.
  const cf=[];
  let v=alpha,w=S,p=1n,d=0n,pp=0n,dd=1n;
  while(w!==0n) {
    const a=v/w,np=a*p+pp,nd=a*d+dd;
    [pp,p]=[p,np];[dd,d]=[d,nd];
    if(d>qmax) break;
    cf.push({p,d,pp,dd,t:alpha*d-S*p,tt:alpha*dd-S*pp,det:d*pp-p*dd});
    [v,w]=[w,v%w];
  }
  let index=0,dyads=0,classes=0,checked=0;
  const solutions=[];
  for(let b=1n;b<=qmax;b*=2n) {
    ++dyads;
    while(index+1<cf.length && cf[index+1].d<=b) ++index;
    const {p,d,pp,dd,t,tt,det}=cf[index];
    if(abs(det)!==1n) throw Error('determinant');
    const qbMax=2n*b-1n<qmax?2n*b-1n:qmax;
    const jmax=(d*S*K+2n*b*b*abs(t))/(b*S);
    const jResidue=mod(-det*p*s,m),hResidue=mod(det*pp*s,m);
    for(let j=-jmax+mod(jResidue+jmax,m);j<=jmax;j+=m) {
      ++classes;
      let lo=ceilDiv(b-j*dd,d),hi=floorDiv(qbMax-j*dd,d);
      const W=S*K/b;
      if(t===0n) {
        if(abs(j*tt)>W) continue;
      } else {
        const low=-W-j*tt,high=W-j*tt;
        const lo2=t>0n?ceilDiv(low,t):ceilDiv(high,t);
        const hi2=t>0n?floorDiv(high,t):floorDiv(low,t);
        if(lo<lo2) lo=lo2;
        if(hi>hi2) hi=hi2;
      }
      for(let h=lo+mod(hResidue-lo,m);h<=hi;h+=m) {
        const q=h*d+j*dd,y=h*p+j*pp;
        if(mod(q-s,m)!==0n || mod(y,m)!==0n) throw Error('lattice residue');
        if(q<=s || y<=0n) continue;
        const x=(q-s)/m,k=y/m;
        ++checked;
        if(k**4n===x*(((A*x+B)*x+C)*x+D)) solutions.push([x.toString(),k.toString()]);
      }
    }
  }
  return {coefficients:coefs.map(String),tmax:tmax.toString(),m:m.toString(),s:s.toString(),
    K:K.toString(),dyads,classes,checked,solutions};
}

function fourthFreeRad(s,primesOfSum) {
  return primesOfSum.reduce((r,p)=>s%BigInt(p)===0n?r*BigInt(p):r,1n);
}
function fiveStrip(poly,s,rad,limit) {
  const [A,B,C,D,E]=poly.map(x=>x*s);
  const div=gcd(B,4n*A),m=4n*A/div,b=B/div;
  const enumError=abs(C*m*m-6n*A*b*b)*m*m+abs(D*m**3n-4n*A*b**3n)*m+
    abs(E*m**4n-A*b**4n);
  const K=ceilDiv(enumError,4n*fourthRoot(A**3n)*m**4n*rad*rad)+1n;
  const maxT=limit/rad,den=m*rad,S=16n*(den*maxT+b+1n)**2n;
  const alpha=fourthRoot(A*S**4n), offset=alpha*b;
  const cf=[];
  let v=alpha,w=S,p=1n,d=0n,pp=0n,dd=1n;
  while(w!==0n) {
    const a=v/w,np=a*p+pp,nd=a*d+dd;
    [pp,p]=[p,np];[dd,d]=[d,nd];
    if(d>maxT) break;
    cf.push({p,d,pp,dd,t:alpha*d-S*p,tt:alpha*dd-S*pp,det:d*pp-p*dd});
    [v,w]=[w,v%w];
  }
  const full=S*den;
  let index=0,dyads=0,classes=0,points=0,shaped=0;
  const solutions=[];
  for(let B0=1n;B0<=maxT;B0*=2n) {
    ++dyads;
    while(index+1<cf.length && cf[index+1].d<=B0) ++index;
    const {p,d,pp,dd,t,tt,det}=cf[index];
    if(abs(det)!==1n) throw Error('non-unit determinant');
    const upperT=2n*B0-1n<maxT?2n*B0-1n:maxT;
    const center=d*offset, radius=ceilDiv(full*d*K,B0)+2n*B0*den*abs(t);
    const loJ=ceilDiv(center-radius,full), hiJ=floorDiv(center+radius,full);
    for(let j0=loJ;j0<=hiJ;++j0) {
      ++classes;
      const j=det*j0;
      let lo=ceilDiv(B0-j*dd,d), hi=floorDiv(upperT-j*dd,d);
      const bound=full*K/B0, intercept=den*j*tt+offset, slope=den*t;
      if(slope===0n) {
        if(abs(intercept)>bound) continue;
      } else {
        const low=-bound-intercept,high=bound-intercept;
        const a=slope>0n?ceilDiv(low,slope):ceilDiv(high,slope);
        const b0=slope>0n?floorDiv(high,slope):floorDiv(low,slope);
        if(lo<a)lo=a;
        if(hi>b0)hi=b0;
      }
      for(let h=lo;h<=hi;++h) {
        ++points;
        const T=h*d+j*dd,Y=h*p+j*pp;
        const param=rad*T,y=rad*Y;
        if(y<=0n || param%s) continue;
        const x=fourthRoot(param/s);
        if(x**4n!==param/s) continue;
        ++shaped;
        if(y**4n===(((A*param+B)*param+C)*param+D)*param+E) {
          const k=x*y;
          if(k**4n!==param*((((poly[0]*param+poly[1])*param+poly[2])*param+poly[3])*param+poly[4]))
            throw Error('failed original identity');
          solutions.push([param.toString(),k.toString()]);
        }
      }
    }
  }
  return {s:s.toString(),rad:rad.toString(),K:K.toString(),dyads,classes,points,shaped,solutions};
}

function templates(r) {
  function gcdN(a,b) {while(b) [a,b]=[b,a%b];return a;}
  const out=[];
  function choose(left,a,b,last,word) {
    if(left===1) {
      if(b%a || b/a<=last) return;
      const den=word.concat(b/a),lcm=den.reduce((v,w)=>v/gcdN(v,w)*w,1);
      const slopes=den.map(x=>lcm/x).sort((p,q)=>p-q);
      out.push({den,slopes});
      return;
    }
    for(let x=Math.max(last+1,Math.floor(b/a)+1);x<=Math.floor(left*b/a);++x) {
      const c=a*x-b,d=b*x,g=gcdN(c,d);
      choose(left-1,c/g,d/g,x,word.concat(x));
    }
  }
  choose(r,1,1,1,[]);return out;
}
function splitFourth(n) {
  const out=[1n],primes=[];
  for(let p=2;p*p<=n;++p) {
    if(n%p) continue;
    primes.push(p);
    while(n%p===0)n/=p;
  }
  if(n>1) primes.push(n);
  for(const p0 of primes) {
    const p=BigInt(p0),len=out.length;
    for(let i=0;i<len;i++) for(let j=1n;j<=3n;j++) out.push(out[i]*p**j);
  }
  return out;
}

function localFourthFilter(coefs,s,moduli) {
  for(const rec of moduli) {
    const m=rec.m, z=Number(s%BigInt(m)), c=coefs.map(v=>Number(v%BigInt(m)));
    let works=false;
    for(const v of rec.fourth) {
      const t=z*v%m;
      let f=0;
      for(const a of c) f=(f*t+a)%m;
      if(rec.allowed[z*f%m]) {works=true;break;}
    }
    if(!works) return m;
  }
  return 0;
}
function fourthModuli(ms) {
  return ms.map(m=>{
    const allowed=new Uint8Array(m),fourth=[];
    for(let x=0;x<m;++x) {
      const square=x*x%m, q=square*square%m;
      if(!allowed[q]) {allowed[q]=1;fourth.push(q);}
    }
    return {m,allowed,fourth};
  });
}

function integerSqrt(n) {
  if(n<2n) return n;
  let z=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;) {const t=(z+n/z)/2n;if(t>=z)return z;z=t;}
}
function squareLeadingTail(coefs) {
  const [A,B,C,D,E=0n]=coefs,a=integerSqrt(A);
  if(a*a!==A) return null;
  const n=8n*a**3n, r2=n*a, r1=4n*a*a*B, r0=4n*a*a*C-B*B;
  if(n*n*A!==r2*r2 || n*n*B!==2n*r2*r1 || n*n*C!==r1*r1+2n*r2*r0)
    throw Error('expansion');
  const d1=n*n*D-2n*r1*r0, d0=n*n*E-r0*r0;
  if(d1===0n && d0===0n) throw Error('quartic is already a square');
  return abs(d1)+abs(d0)+abs(r0)+1n;
}

function regress() {
  const cases=[];
  for(const [s,r] of [[1n,1n],[2n,2n],[3n,3n],[4n,2n],[5n,5n],[6n,6n],[8n,2n],[9n,3n],[12n,6n]]) {
    const t=s,A=2n,B=3n,C=4n,D=5n,leading=((A*t+B)*t+C)*t*t+D*t;
    let y=r;
    while(y**4n<=s*leading)y+=r;
    const E=y**4n/s-leading,poly=[A,B,C,D,E];
    const so=fiveStrip(poly,s,r,128n).solutions;
    const direct=[];
    for(let k0=1n;s*k0**4n<=128n;k0++) {
      const p=s*k0**4n,q=s*((((A*p+B)*p+C)*p+D)*p+E),yy=fourthRoot(q);
      if(yy**4n===q)direct.push([p.toString(),(k0*yy).toString()]);
    }
    if(JSON.stringify(so)!==JSON.stringify(direct) || !so.length) throw Error('positive regression');
    cases.push({s:s.toString(),rad:r.toString(),solutions:so});
  }
  return cases;
}

function directGrid(forms,limit) {
  let tests=0;
  const solutions=[];
  for(const {slopes} of forms) {
    for(let t=1n;t<=limit;t++) {
      const value=slopes.reduce((z,a)=>z*(1n+BigInt(a)*t),1n)-1n;
      let lower=0n,upper=1n;
      while(upper**4n<value) upper*=2n;
      while(upper-lower>1n) {
        const mid=(upper+lower)/2n;
        if(mid**4n<value) lower=mid; else upper=mid;
      }
      ++tests;
      if(upper**4n===value) solutions.push({slopes,t:t.toString(),k:upper.toString()});
    }
  }
  return {limit:limit.toString(),tests,solutions};
}

function run(bits=1024) {
  if(!Number.isInteger(bits) || bits<1) throw Error('positive bit bound required');
  const limit=1n<<BigInt(bits),four=templates(4),five=templates(5);
  const fourth=four.map(({slopes})=>{
    const c=coefficients(slopes);
    return {slopes,...positiveFourthPowers(c,limit),tail:squareLeadingTail(c)?.toString()||null};
  });
  const M=[16,256,4096,81,729,6561,625,3125,2401,14641,28561,17,29,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,241];
  const ms=fourthModuli(M),obstructions={},fifth=[];
  for(let i=0;i<five.length;i++) {
    const {slopes}=five[i],c=coefficients(slopes),sum=Number(c[4]);
    const primes=[];
    let part=sum;
    for(let p=2;p<=part;p++) if(part%p===0) {
      primes.push(p);while(part%p===0)part/=p;
    }
    for(const s of splitFourth(sum)) {
      const blocked=localFourthFilter(c,s,ms);
      obstructions[blocked]=(obstructions[blocked]||0)+1;
      if(blocked) continue;
      const rad=fourthFreeRad(s,primes),r=fiveStrip(c,s,rad,limit);
      const bound=squareLeadingTail(c.map(v=>v*s));
      fifth.push({i,slopes,...r,tail:bound===null?null:bound.toString()});
    }
  }
  const calibration4=positiveFourthPowers([2n,1n,3n,10n],8192n).solutions;
  if(JSON.stringify(calibration4)!=='[["1","2"]]') throw Error('four-factor positive calibration');
  const calibration5=regress(),direct=directGrid([...four,...five],4096n);
  return {bits,fourth,fiveTemplates:five,moduli:M,obstructions,fifth,calibration4,calibration5,direct};
}
if(require.main===module) console.log(JSON.stringify(run(),null,2));
