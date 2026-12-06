function auxPell() {
  const min=(a,b)=>a<b?a:b;
  const mod=(a,m)=>(a%m+m)%m;
  function root(n) { if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y;} }
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  function inv(a,m){if(m===1n)return 0n;let x=1n,y=0n,b=m;while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error('no inverse');return mod(x,m)}
  function pow(a,b,p){let r=1n;for(;b;b/=2n,a=a*a%p)if(b%2n)r=r*a%p;return r}
  function factor(n){let r=[];for(let p=2;p*p<=n;p=p===2?3:p+2)if(n%p===0){let e=0;while(n%p===0){e++;n/=p;}r.push([p,e])}if(n>1)r.push([n,1]);return r}
  function roots(D,p,e){
    if(p===2n){let rs=[0n],m=1n;for(let i=0;i<e;i++){rs=rs.flatMap(z=>[z,z+m]).filter(z=>mod(z*z-D,2n*m)===0n);m*=2n}return rs}
    const d=mod(D,p);if(!d)return e===1?[0n]:[];
    if(pow(d,(p-1n)/2n,p)!==1n)return [];
    let t=p-1n,k=0;while(!(t%2n)){t/=2n;k++}
    let y;
    if(k===1)y=pow(d,(p+1n)/4n,p);
    else{let a=2n;while(pow(a,(p-1n)/2n,p)===1n)a++;let c=pow(a,t,p),v=pow(d,t,p);y=pow(d,(t+1n)/2n,p);while(v!==1n){let i=1,w=v*v%p;while(w!==1n){w=w*w%p;i++;}const b=pow(c,1n<<BigInt(k-i-1),p);y=y*b%p;c=b*b%p;v=v*c%p;k=i;}}
    let M=p;for(let i=1;i<e;i++){const b=mod((D-y*y)/M*inv(2n*y%p,p),p);y+=M*b;M*=p}return [y,M-y];
  }
  function unit(D) {const s=root(D);let P=0n,Q=1n,a=s,n=1n,o=0n,d=0n,e=1n;for(;;){[n,o]=[a*n+o,n];[d,e]=[a*d+e,d];P=a*Q-P;Q=(D-P*P)/Q;if(Q===1n&&n*n-D*d*d===1n)return [n,d];a=(s+P)/Q;} }
  function bounded(D,K){
    const [eps,vUnit]=unit(D), sr=root(D), top=K*eps, vmax=root((top*top-K*K)/D);
    const reps=new Map([[String(K),[K,0n]]]);
    let lines=[[1n,0n]];
    for(const [pn,e] of factor(Number(K))){const p=BigInt(pn),choices=[[1n,0n]];for(let j=1;j<=e;j++){let m=p**BigInt(2*j);for(const z of roots(D,p,2*j))choices.push([m,z]);}
      lines=lines.flatMap(([m,z])=>choices.map(([n,v])=>[m*n,z+m*mod((v-z)*inv(m%n,n),n)]));}
    for(const [m,z] of lines){const g=K/root(m),lim=vmax/g;let P=-z,Q=m,n=1n,o=0n,d=0n,e=1n;
      for(;;){let num=P+sr+(Q<0n?1n:0n),a=num/Q;if(num%Q&&(num<0n)!==(Q<0n))a--;
        [n,o]=[a*n+o,n];[d,e]=[a*d+e,d];if(d>lim)break;
        if(d>0n){const h=g*(m*n+z*d),v=g*d;if(h>0n&&h<top&&h*h-D*v*v===K*K)reps.set(String(h),[h,v]);}
        P=a*Q-P;Q=(D-P*P)/Q;}}
    return {P:eps,Q:vUnit,rs:[...reps.values()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0)};
  }
  return {bounded,factor,root,pow};
}

function auxFilter(){
  const table=new Int32Array(65002),primes=[];
  for(let p=2;p<table.length;p++){if(table[p])continue;table[p]=p;if(p<=65000)primes.push(p);for(let j=p*p;j<table.length;j+=p)if(!table[j])table[j]=p;}
  function divide(n){let f=[];while(n>1){let p=table[n],e=0;while(n%p===0){e++;n/=p}f.push([p,e]);}return f}
  function pow(x,n,p){let y=1;while(n){if(n&1)y=y*x%p;x=x*x%p;n>>=1}return y}
  function make(p,unit,D,heights,mul){const b=BigInt(p),d=Number(D%b),[a,e,c]=heights.map(n=>Number(n%b)),s=Number(mul%b);if(!d||!s)return null;
    function product(x,y){return [(x[0]*y[0]+(x[1]*y[1]%p)*d)%p,(x[0]*y[1]+x[1]*y[0])%p]}
    const u=[Number(unit.P%b),Number(unit.Q%b)],ps=[u];for(let j=2;j<=p+1;j*=2)ps.push(product(ps.at(-1),ps.at(-1)));
    function get(n){let x=[1,0];for(let i=0;n;i++,n>>=1)if(n&1)x=product(x,ps[i]);return x}
    let order=p-(pow(d,(p-1)/2,p)===1?1:-1);for(const [l,e] of divide(order)){for(let j=0;j<e;j++){const [x,y]=get(order/l);if(x!==1||y!==0)break;order/=l}}
    const stage=Math.max(1,...divide(order).map(([p,e])=>p**e)),den=2*a*e%p,inv=pow(den,p-2,p),o=(a+e)%p;
    function passes(h){if(!den)return h===o;let x=(h-o+p)*inv%p;return [1+a*x,(1+e*x)%p*s,(1+c*x)%p*s].every(v=>pow(v%p,(p-1)/2,p)!==p-1)}
    function sieve(rows){const map=new Map;for(const row of rows){const u=Number(row.u%b),v=Number(row.v%b);
      row.ns=row.ns.filter(n=>{const ni=Number(n%BigInt(order));if(!map.has(ni))map.set(ni,get(ni));const g=map.get(ni);return passes((u*g[0]+(d*v%p)*g[1])%p)});}}
    return {stage,sieve};
  }
  function run(h,T,math){const H=BigInt(h*h),B=(H-1n)/2n,G=2n*BigInt(h)*B,A=(BigInt(T)**2n-1n)/H,E=(B*B*A-1n)/H;
    const j=-(h+1)/2,a=G*A,b=G*E,N=1n+2n*H*E;let P=1n,Q=1n;for(let s=0;s>j;s--)[P,Q]=[N*P-a*Q,N*Q-b*P];
    const u=(P*P-1n)/a,w=N*u+P*Q,C=(a+b+2n*(N+1n)*w)/G;
    const kernel=n=>math.factor(Number(n)).reduce((r,[p,e])=>e%2?r*BigInt(p):r,1n),D=kernel(E),ds=kernel(A);
    const first=math.bounded(D,E-A),bound=10n**24n*C*C*BigInt(4*C.toString().length+10)**4n;
    const stages=Array.from({length:651},()=>[]), atEnd=[];for(const p of primes){if(p===2)continue;const t=make(p,first,D,[A,E,C],ds);if(!t)continue;if(t.stage<651)stages[t.stage].push(t);atEnd.push(t);}
    let rows=first.rs.map(([u,v],idx)=>({u,v,idx,ns:[0n]})),modulus=1n,at=0;
    for(let i=1;i<=650&&rows.length&&modulus<bound;i++){at=i;
      if(i>1&&divide(i).length===1){const l=table[i],old=modulus;modulus*=BigInt(l);
        for(const r of rows){const pp=[];if(r.ns.length*l>200000)throw Error('capacity');for(const n of r.ns)for(let j=0;j<l;j++){let v=n+old*BigInt(j);if(v<bound)pp.push(v)}r.ns=pp;}}
      for(const t of stages[i]){t.sieve(rows);rows=rows.filter(r=>r.ns.length);if(!rows.length)break}}
    if(rows.length&&modulus<bound)throw Error('bound');
    const result=[];for(const r of rows)for(const n of r.ns){if(n>5000n){let one=[{...r,ns:[n]}];for(const t of atEnd){t.sieve(one);if(!one[0].ns.length)break}if(one[0].ns.length)throw Error('large point');continue}
      let u=r.u,v=r.v;for(let k=0n;k<n;k++)[u,v]=[first.P*u+D*first.Q*v,first.Q*u+first.P*v];
      if(u<=A+E||(u-A-E)%(2n*A*E))continue;let x=(u-A-E)/(2n*A*E);
      if([A,E,C].every((a,i)=>{const d=i?ds:1n,y=a*x+1n;return !(y%d)&&math.root(y/d)**2n===y/d})) result.push([String(x),r.idx,String(n)]);}
    return {h,T,at,reps:first.rs.length,result};
  }
  return run;
}

const math=auxPell(), test=auxFilter(), rows=[];
for(const h of [5,7]) {
  const H=h*h;
  for(let T=2;T<=50000;T++) {
    if((T*T-1-4*H)%(H*H)!==0) continue;
    const row=test(h,T,math);
    if(row.result.length!==1 || row.result[0][0]!==String(H)) throw Error('Additional fixed-class input');
    rows.push(row);
  }
}
console.log(JSON.stringify(rows,null,2));
