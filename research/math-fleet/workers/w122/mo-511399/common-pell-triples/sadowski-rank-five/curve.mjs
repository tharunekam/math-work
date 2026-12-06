
function curve() {
  const roots=[0n,466830n,480260n],A=-947090n,B=roots[1]*roots[2];
  const gs=[[489060,-9781200],[487179,-8282043],[483210,-4832100],[480480,-1201200],[495144,14445288]].map(p=>[BigInt(p[0]),BigInt(p[1]),1n]);
  function gcd(a,b) {
    if(a<0n)a=-a;
    if(b<0n)b=-b;
    while(b)[a,b]=[b,a%b];
    return a;
  }
  function sqrt(n) {
    if(n<0n)throw Error('negative');
    if(n<2n)return n;
    let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
    for(;;) {
      let b=(a+n/a)>>1n;
      if(b>=a)return a;
      a=b;
    }
  }
  function norm(x,y,z) {
    if(!z)return null;
    if(z<0n) {
      z=-z;
      y=-y;
    }
    const g=gcd(x,z*z),h=sqrt(g);
    if(h*h!==g||y%(h*g))throw Error('fraction');
    return [x/g,y/(g*h),z/h];
  }
  function add(P,Q) {
    if(!P)return Q;
    if(!Q)return P;
    const [x,y,d]=P,[v,w,e]=Q,dd=d*d,ee=e*e,U=x*ee,V=v*dd,S=y*ee*e,T=w*dd*d;
    let h,m,z,X;
    if(U===V) {
      if(T!==S||!y)return null;
      h=2n*y;
      m=3n*x*x+2n*A*x*dd+B*dd*dd;
      z=h*d;
      X=m*m-2n*x*h*h-A*z*z;
      return norm(X,m*(x*h*h-X)-y*h*h*h,z);
    }
    h=V-U;
    m=T-S;
    z=h*d*e;
    X=m*m-(U+V)*h*h-A*z*z;
    return norm(X,m*(U*h*h-X)-S*h*h*h,z);
  }
  return  {
    gs,roots,A,B,gcd,sqrt,add
  };
}
function gram() {
  const  {
    gs,add,A,B,gcd
  }
  =curve(),D=24576n,E=100000000n,M=1000000n;
  function hh(P) {
    let n=P[0],d=P[2]**2n;
    for(let i=0;i<6;i++) {
      const f=(n*n-B*d*d)**2n,g=4n*n*d*(n*n+A*n*d+B*d*d),v=gcd(f,g);
      n=f/v;
      d=g/v;
      if(d<0n) {
        d=-d;
        n=-n;
      }
    }
    const a=n<0n?-n:n,h=BigInt((a>d?a:d).toString(2).length);
    return [((h-1n)*3n*69314718n-420n*E)*M/(D*E),(h*3n*69314719n+60n*E)*M/(D*E)+1n];
  }
  const hs=gs.map(hh),box=[];
  for(let i=0;i<5;i++)for(let j=i;j<5;j++) {
    if(i===j)box.push([i,j,...hs[i].map(Number)]);
    else {
      const h=hh(add(gs[i],gs[j]));
      box.push([i,j,Number((h[0]-hs[i][1]-hs[j][1])/2n-1n),Number((h[1]-hs[i][0]-hs[j][0])/2n+1n)]);
    }
  }
  return box;
}
function gramBounds(box) {
  const n=5,S=Array.from( {
    length:n
  },()=>Array(n)),errors=Array(n).fill(0);
  for(const [i,j,l,u]of box) {
    S[i][j]=S[j][i]=BigInt(l+u);
    errors[i]+=u-l;
    if(i!==j)errors[j]+=u-l;
  }
  const err=BigInt(Math.max(...errors));
  for(let i=0;i<n;i++)S[i][i]-=err;
  function det(z) {
    if(!z.length)return 1n;
    return z[0].reduce((v,a,i)=>v+(i%2?-1n:1n)*a*det(z.slice(1).map(r=>r.filter((_,j)=>j!==i))),0n);
  }
  const out=[];
  for(let k=1;k<=n;k++) {
    const rest=Array.from( {
      length:n-k
    },(_,i)=>k+i),D=det(rest.map(i=>rest.map(j=>S[i][j]))),q=[];
    if(D<=0n)throw Error('Gram pivot');
    for(let i=0;i<k;i++)for(let j=i;j<k;j++) {
      const rows=[i,...rest],cols=[j,...rest],N=det(rows.map(r=>cols.map(c=>S[r][c])));
      const lo=N>=0n?N/D:-((-N+D-1n)/D),hi=-(-N>=0n?(-N)/D:-((N+D-1n)/D));
      q.push([i,j,Number(lo),Number(hi)]);
    }
    out.push(q);
  }
  return out;
}
function verificationConstants(box) {
  const S=Array.from( {
    length:5
  },()=>Array(5)),rad=Array(5).fill(0);
  for(const [i,j,l,u] of box) {
    S[i][j]=S[j][i]=BigInt(l+u);
    rad[i]+=u-l;
    if(i!==j)rad[j]+=u-l;
  }
  const e=BigInt(Math.max(...rad));
  function det(a) {
    if(!a.length)return 1n;
    return a[0].reduce((sum,x,j)=>sum+(j%2?-1n:1n)*x*det(a.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);
  }
  const upper=S.map((r,i)=>r.map((v,j)=>v+(i===j?e:0n)));
  const lower=S.map((r,i)=>r.map((v,j)=>v-(i===j?e+182638n:0n)));
  const minors=Array.from( {
    length:5
  },(_,i)=>det(lower.slice(0,i+1).map(r=>r.slice(0,i+1))));
  if(minors.some(v=>v<=0n)||det(upper)>=11n*2000000n**5n)throw Error('Gram enclosure');
  return  {
    scale:2000000,error:String(e),upperDeterminant:String(det(upper)),positiveMinors:minors.map(String)
  };
}
function isogenyChecks() {
  const degrees=[3,5,7,11,13,17,19,37,43,67,163],out= {
  },torsion= {
  };
  for(const l of [23,29,31,71]) {
    const squares=Array(l).fill(0);
    for(let a=0;a<l;a++)squares[a*a%l]++;
    let order=1;
    for(let x=0;x<l;x++) {
      const f=x*(x-466830%l)*(x-480260%l);
      order+=squares[(f%l+l)%l];
    }
    torsion[l]=order;
    for(const p of degrees) {
      if(out[p]||p===l)continue;
      const a=l+1-order,d=((a*a-4*l)%p+p)%p;
      let square=false;
      for(let k=0;k<p;k++)if(k*k%p===d)square=true;
      if(!square)out[p]=[l,order,d];
    }
  }
  if(Object.keys(out).length!==degrees.length)throw Error('odd isogeny residue');
  return  {
    oddIsogenies:out,torsionCounts:torsion
  };
}
function checkGenerators() {
  const  {
    roots,gs,sqrt,add
  }
  =curve();
  for(const [x,y]of gs)if(y*y!==roots.reduce((v,e)=>v*(x-e),1n))throw Error('generator off curve');
  const original=[4n,266436n,15248601n,21479364n,63936324n,1037903409n];
  const shifts=[31680n,1965600n,69189120n],halves=[];
  for(const x of original) {
    const r=shifts.map(e=>sqrt(x+e));
    if(!r.every((v,i)=>v*v===x+shifts[i]))throw Error('bad published input');
    const y=r.reduce((a,b)=>a*b,1n);
    r[0]=-r[0];
    const h=r[0]*r[1]+r[0]*r[2]+r[1]*r[2];
    const X=x+h+shifts[2],Y=-y-(r[0]+r[1]+r[2])*h;
    if(X%144n||Y%1728n)throw Error('halving scale');
    const P=[X/144n,Y/1728n,1n],R=add(P,P);
    if(R[0]*144n!==(x+shifts[2])*R[2]**2n||R[1]*1728n!==y*R[2]**3n)throw Error('halving check');
    halves.push(P);
  }
  const T=[480260n,0n,1n],neg=P=>[P[0],-P[1],P[2]];
  if(add(add(add(halves[1],neg(halves[2])),neg(halves[3])),T)!==null)throw Error('second generator relation');
  if(add(add(add(halves[0],neg(halves[1])),neg(halves[5])),T)!==null)throw Error('first generator relation');
  return halves.map(P=>P.map(String));
}

export {curve, gram, gramBounds, verificationConstants, isogenyChecks, checkGenerators};
