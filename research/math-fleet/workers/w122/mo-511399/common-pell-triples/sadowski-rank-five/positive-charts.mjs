import {curve, gramBounds} from './curve.mjs';

function searchFive(limit,box) {
  const  {
    gs,roots,gcd,add
  }
  =curve(),p=roots[1]/10n,q=roots[2]/10n,schur=gramBounds(box),w=Array(5).fill(0),S=1e12;
  const theta=[-231325003580,-208661069188,-141865465784,-40008447592,286498015901];
  const bins=Array.from( {
    length:45
  },(_,k)=>Math.ceil(S/2**k));
  const powers=gs.map(P=> {
    const pos=[null,P];for(let k=2;k<=limit;k++)pos.push(add(pos[k-1],P));return Array.from( {
      length:2*limit+1
    },(_,i)=> {
      const m=i-limit,R=pos[Math.abs(m)];return m<0&&R?[R[0],-R[1],R[2]]:R;
    });
  });
  const candidate=new Map(),visited=Array(6).fill(0);
  let tested=0,finite=0;
  function point(n,d,t) {
    if(!d)return;
    if(d<0n) {
      d=-d;
      n=-n;
    }
    d*=10n;
    const g=gcd(n,d);
    n/=g;
    d/=g;
    finite++;
    if(n<=2n*q*d||q*(q-p)*d*d>=p*n)return;
    const key=n+'/'+d;
    if(candidate.has(key))throw Error('coordinates coincided');
    candidate.set(key,[String(n),String(d),w.slice(),t]);
  }
  function go(i,active) {
    visited[i]++;
    let h=0;
    if(i) {
      for(const [a,b,l,u]of schur[i-1]) {
        const f=w[a]*w[b]*(a===b?1:2);
        h+=f*(f<0?u:l);
      }
      if(h>=120000000)return;
    }
    if(i<5) {
      for(let t=active?-limit:0;t<=limit;t++) {
        w[i]=t;
        go(i+1,active||t!==0);
      }
      return;
    }
    let ir=0,e=0;
    for(let j=0;j<5;j++) {
      ir+=w[j]*theta[j];
      e+=Math.abs(w[j]);
    }
    const v=(ir%S+S)%S,dist=Math.min(v,S-v)-e;
    if(dist>0) {
      let k=0;
      while(k<bins.length&&dist<bins[k])k++;
      if(k>=bins.length)throw Error('phase');
      if(h>=(26+2*k)*2000000)return;
    }
    tested++;
    let P=null;
    for(let j=0;j<5;j++)P=add(P,powers[j][w[j]+limit]);
    if(!P)return;
    const [x,y,z]=P,d=z*z;
    point(x,d,-1);
    for(let t=0;t<3;t++) {
      const e=roots[t],h=x-e*d;
      point(e*h+d*(e-roots[(t+1)%3])*(e-roots[(t+2)%3]),h,t);
    }
  }
  go(0,false);
  return  {
    limit,visited,tested,finite,eligible:[...candidate.values()],p:String(p),q:String(q)
  };
}
function allCharts(record) {
  const  {
    gcd,sqrt
  }
  =curve(),p=BigInt(record.p),q=BigInt(record.q);
  function pow(a,k,n) {
    let r=1n;
    for(;k;k>>=1n,a=a*a%n)if(k&1n)r=r*a%n;
    return r;
  }
  function prime(n) {
    if(n<2n)return false;
    for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]) {
      if(n%p===0n)return n===p;
    }
    if(n>=1n<<64n)throw Error('prime certificate range');
    let d=n-1n,s=0;
    while(!(d&1n)) {
      d>>=1n;
      s++;
    }
    for(let a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]) {
      a%=n;
      if(!a)continue;
      let x=pow(a,d,n);
      if(x===1n||x===n-1n)continue;
      let ok=false;
      for(let i=1;i<s;i++) {
        x=x*x%n;
        if(x===n-1n) {
          ok=true;
          break;
        }
      }
      if(!ok)return false;
    }
    return true;
  }
  function factor(n,m) {
    if(n===1n)return;
    if(prime(n)) {
      m.set(n,(m.get(n)||0)+1);
      return;
    }
    for(let p=2n;p<=97n;p++) {
      if(n%p===0n) {
        factor(p,m);
        factor(n/p,m);
        return;
      }
    }
    for(let c=1n;;c++) {
      let x=2n,y=2n,g=1n;
      while(g===1n) {
        x=(x*x+c)%n;
        y=(y*y+c)%n;
        y=(y*y+c)%n;
        g=gcd(x-y,n);
      }
      if(g!==n) {
        factor(g,m);
        factor(n/g,m);
        return;
      }
    }
  }
  const rows=[];
  let divs=0,quot=0,ratios=0;
  for(const [num,den]of record.eligible) {
    const N=BigInt(num),D=BigInt(den),m=new Map();
    factor(N,m);
    factor(N-p*D,m);
    const candidates=[1n];
    for(const [b,e]of m) {
      const old=candidates.slice();
      let v=1n;
      for(let i=0;i<e;i++) {
        v*=b;
        for(const x of old)candidates.push(x*v);
      }
    }
    for(const E of candidates) {
      divs++;
      if(E>=N||(N-E)%(p*D))continue;
      const k=(N-E)/(p*D);
      if(k<2n||q*D*k>=N)continue;
      quot++;
      const F=N-q*D*k,a=k*(N-p*D),b=k*(N-q*D);
      if(a%E||b%F)continue;
      ratios++;
      const j=a/E,l=b/F,y=sqrt(k*j*l);
      if(y*y!==k*j*l)continue;
      const x=gcd(k-1n,gcd(j-1n,l-1n)),abc=[k-1n,j-1n,l-1n].map(a=>a/x);
      if(abc.reduce((v,a)=>v*(a*x+1n),1n)!==y*y)throw Error('wrong original square');
      rows.push( {
        z:[num,den],abc:abc.map(String),x:String(x),y:String(y)
      });
    }
  }
  return  {
    divs,quot,ratios,rows
  };
}

export {searchFive, allCharts};
