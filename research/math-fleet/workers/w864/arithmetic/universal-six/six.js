'use strict';
function abs(x) { return x<0n?-x:x; }
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function floorDiv(a,b) {
  if(b<0n) return floorDiv(-a,-b);
  let z=a/b;
  return a%b<0n?z-1n:z;
}
function ceilDiv(a,b) {return -floorDiv(-a,b);}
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
const localModuli=[16,256,4096,81,729,6561,625,3125,2401,14641,28561,17,29,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,241];
function sexticTail(c) {
  const [A,B,C,D,E,F]=c,a=integerSqrt(A);
  if(a*a!==A) return null;
  function rat(n,d) {const g=gcd(abs(n),d);return [n/g,d/g];}
  const [q2,h2]=rat(B,2n*a);
  const [q1,h1]=rat(C*h2*h2-q2*q2,2n*a*h2*h2);
  const [q0,h0]=rat(D*h1*h2-2n*q1*q2,2n*a*h1*h2);
  function lcm(a,b){return a/gcd(a,b)*b;}
  const n=lcm(lcm(h0,h1),h2),r3=n*a,r2=n/h2*q2,r1=n/h1*q1,r0=n/h0*q0;
  if(n*n*A!==r3*r3 || n*n*B!==2n*r3*r2 || n*n*C!==r2*r2+2n*r3*r1 ||
     n*n*D!==2n*r3*r0+2n*r2*r1) throw Error('cubic square terms');
  const d2=n*n*E-r1*r1-2n*r2*r0,d1=n*n*F-2n*r1*r0,d0=-r0*r0;
  function max(a,b) {return a>b?a:b;}
  if(d2===0n && d1===0n && d0===0n) throw Error('square polynomial');
  const residual=ceilDiv(abs(d2)+abs(d1)+abs(d0),r3);
  const positive=ceilDiv(abs(r2)+abs(r1)+abs(r0),r3);
  const roots=d2!==0n?1n+ceilDiv(max(abs(d1),abs(d0)),abs(d2)):
                     (d1!==0n?ceilDiv(abs(d0),abs(d1)):0n);
  return max(positive,max(roots,residual))+1n;
}
function sixFilterTables(c,s) {
  const mods=[16,81,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193];
  const out=[];
  for(const m of mods) {
    const ri=Number(s%BigInt(m)),ci=c.map(y=>Number(y%BigInt(m)));
    const fourth=new Uint8Array(m),pow=[];
    for(let j=0;j<m;j++) {const z=j*j%m;pow.push(z*z%m);fourth[pow[j]]=1;}
    const residues=[],allowed=new Uint8Array(m);
    for(let j=0;j<m;j++) {
      const t=ri*pow[j]%m;
      let F=0;for(const v of ci)F=(F*t+v)%m;
      if(fourth[ri*F%m]) {residues.push(j);allowed[j]=1;}
    }
    out.push({m,residues,allowed});
  }
  return out.sort((a,b)=>a.residues.length*b.m-b.residues.length*a.m);
}
function sixCandidates(c,s,xmax) {
  const tables=sixFilterTables(c,s),primary=tables[0];
  let tested=0,exact=0;
  const hits=[];
  for(const cls of primary.residues) {
    for(let x=cls || primary.m;x<=xmax;x+=primary.m) {
      ++tested;
      let good=true;
      for(let i=1;i<tables.length;++i) {
        if(!tables[i].allowed[x%tables[i].m]) {good=false;break;}
      }
      if(!good) continue;
      ++exact;
      const X=BigInt(x),t=s*X**4n;
      let F=0n;for(const a of c)F=F*t+a;
      const y=fourthRoot(s*F);
      if(y**4n===s*F) {
        const k=X*y;
        if(k**4n!==t*F)throw Error('original sextic');
        hits.push({x,t:t.toString(),k:k.toString()});
      }
    }
  }
  return {tested,exact,hits};
}
function runSix(first,last,xmax) {
  const forms=templates(6),mods=fourthModuli(localModuli);
  if(!(0<=first && first<=last && last<forms.length && Number.isSafeInteger(xmax) && xmax>0))
    throw Error('invalid range');
  const out={first,last,xmax,templates:forms.length,parts:0,local:0,ordinary:0,tested:0,
    exact:0,squareTemplates:0,globalTemplates:0,squareParts:0,largestNeededX:0,hits:[]};
  for(let i=first;i<=last;i++) {
    const c=coefficients(forms[i].slopes),sum=Number(c[5]);
    const tail=sexticTail(c);
    if(tail!==null) ++out.squareTemplates;
    let global=tail!==null;
    for(const s of splitFourth(sum)) {
      ++out.parts;
      if(localFourthFilter(c,s,mods)) {++out.local;continue;}
      ++out.ordinary;
      if(tail!==null) {
        ++out.squareParts;
        const xmaxNeeded=fourthRoot(tail/s);
        out.largestNeededX=Math.max(out.largestNeededX,Number(xmaxNeeded));
        if(xmaxNeeded>BigInt(xmax)) global=false;
      }
      const r=sixCandidates(c,s,xmax);
      out.tested+=r.tested;out.exact+=r.exact;
      for(const h of r.hits){out.hits.push({i,s:s.toString(),...h});global=false;}
    }
    if(global) ++out.globalTemplates;
  }
  return out;
}
if(require.main===module) {
  const args=process.argv.slice(2).map(Number);
  console.log(JSON.stringify(runSix(args[0]??0,args[1]??2319,args[2]??100000),null,2));
}
