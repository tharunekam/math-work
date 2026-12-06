const Z=BigInt;
function primesOf(value) {
  function gcd(x,y) {
    while (y) [x,y] = [y,x%y];
    return x < 0n ? -x : x;
  }
  function power(x,n,p) {
    let u=1n;
    while(n) { if(n&1n) u=u*x%p; x=x*x%p; n>>=1n; }
    return u;
  }
  function probablePrime(n) {
    if(n<2n) return false;
    for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]) {
      if(n===p) return true;
      if(n%p===0n) return false;
    }
    let t=n-1n,r=0;
    while(!(t&1n)) {t>>=1n;r++;}
    for(let a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]) {
      a%=n;
      if(!a) continue;
      let v=power(a,t,n);
      if(v===1n||v===n-1n) continue;
      let ok=false;
      for(let i=1;i<r;i++){v=v*v%n;if(v===n-1n){ok=true;break;}}
      if(!ok) return false;
    }
    return true;
  }
  function certify(n) {
    if(!probablePrime(n)) return false;
    if(n<2n**64n) return true;
    return primesOf(n-1n).every(([p])=>{
      for(let a=2n;a<=256n;a++) {
        if(power(a,n-1n,n)===1n&&gcd(power(a,(n-1n)/p,n)-1n,n)===1n) return true;
      }
      throw Error('Primality unresolved for '+n);
    });
  }
  const factors=new Map();
  function split(n) {
    if(n===1n)return;
    if(certify(n)){factors.set(n,(factors.get(n)??0)+1);return;}
    let d=1n;
    for(let c=1n;d===1n||d===n;c++) {
      const iterate=x=>(x*x+c)%n;
      let x=2n,y=2n;
      d=1n;
      for(let j=0;d===1n&&j<1000000;j++) {x=iterate(x);y=iterate(iterate(y));d=gcd(x-y,n);}
    }
    split(d);split(n/d);
  }
  let n=BigInt(value);
  if(n<1n) throw Error('Expected a positive factorization input.');
  for(let p=2n;p<=2000n&&p*p<=n;p=p===2n?3n:p+2n) {
    let e=0;
    while(n%p===0n){e++;n/=p;}
    if(e)factors.set(p,e);
  }
  split(n);
  return [...factors].sort(([p],[q])=>p<q?-1:p>q?1:0);
}

function compactSupports(abc,extraModuli=[]){let dif=[[0,1],[0,2],[1,2]],factors=dif.map(([i,j])=>primesOf(abc[j]-abc[i]).map(q=>q[0])),primes=[...new Set(factors.flat())].sort((a,b)=>a<b?-1:a>b?1:0);if(primes.length>23)throw Error('dimension');let masks=abc.map((a,i)=>{let ps=new Set(dif.flatMap(([j,k],p)=>i===j||i===k?factors[p]:[])),out=[0];primes.forEach((p,j)=>{if(ps.has(p)&&a%p!==0n)out=out.concat(out.map(s=>s+(1<<j)))});return out});let w=new Set(masks[2]),ds=new Map([[0,1n]]);function d(mask){if(!ds.has(mask)){let low=mask&-mask;ds.set(mask,d(mask^low)*Z(primes[31-Math.clz32(low)]))}return ds.get(mask)}function pow(a,b,p){let r=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)r=r*a%p;return r}
let leg=masks.map((M,i)=>{let qs=primesOf(abc[i]).map(y=>Z(y[0])).filter(p=>p>2n);return M.filter(m=>qs.every(p=>pow(d(m)%p,(p-1n)/2n,p)===1n))});w=new Set(leg[2]);let arr=[];for(let u of leg[0])for(let v of leg[1])if(w.has(u^v))arr.push([u,v,u^v]);let initial=arr.length;
for(let M of [64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169,289,529,2809,...extraModuli]){const sq=Array.from(new Set(Array.from({length:M},(_,i)=>i*i%M))),W=Math.ceil(M/32),maps=abc.map(()=>new Map),lookup=abc.map(()=>new Map);function table(i,mask){if(maps[i].has(mask))return maps[i].get(mask);let f=Number(d(mask)%Z(M)),V;if(lookup[i].has(f))V=lookup[i].get(f);else{let v=new Uint8Array(M);for(let x of sq)v[f*x%M]=1;V=new Uint32Array(W);let a=Number(abc[i]%BigInt(M));for(let x=0;x<M;x++)if(v[(1+a*x)%M])V[x>>5]|=1<<(x%32);lookup[i].set(f,V)}maps[i].set(mask,V);return V}arr=arr.filter(([a,b,c])=>{let A=table(0,a),B=table(1,b),C=table(2,c);for(let j=0;j<W;j++)if(A[j]&B[j]&C[j])return true;return false})}
return {primes,initial,rows:arr.map(v=>v.map(m=>String(d(m))))}}

function field(x,y){
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  x=Z(x);y=Z(y);return x*y/gcd(x,y)**2n;
}
function originalClasses(abc, extraModuli=[]) {
  const kernels=abc.map(v=>primesOf(v).reduce((n,[p,e])=>e%2?n*BigInt(p):n,1n));
  return compactSupports(abc,extraModuli).rows.map(ds=>{
    const radicands=[[0,1],[0,2],[1,2]].map(([i,j])=>field(field(kernels[i],kernels[j]),ds[3-i-j]));
    return {X:abc,ds,D:radicands.map(String)};
  });
}

function root(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function mod(a,b){a%=b;return a<0n?a+b:a}
function inv(a,m){let x=0n,y=1n,b=m;while(a){let q=b/a;[b,a]=[a,b%a];[x,y]=[y,x-q*y]}if(b!==1n)throw Error('inverse');return mod(x,m)}
function powmod(a,b,p){let v=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)v=v*a%p;return v}
function modroots(d,p,e){if(p===2n){let a=[0n],m=1n;for(let i=0;i<e;i++){let n=2n*m;a=a.flatMap(v=>[v,v+m]).filter(v=>mod(v*v-d,n)===0n);m=n}return a}
let x=mod(d,p);if(!x){if(d%(p*p)===0n)throw Error('squarefree radicand');return e===1?[0n]:[]}
if(powmod(x,(p-1n)/2n,p)!==1n)return[];let q=p-1n,s=0;while(!(q&1n)){s++;q>>=1n}let y;if(s===1)y=powmod(x,(p+1n)/4n,p);else{let n=2n;while(powmod(n,(p-1n)/2n,p)===1n)n++;let c=powmod(n,q,p),t=powmod(x,q,p),m=s;y=powmod(x,(q+1n)/2n,p);while(t!==1n){let j=1,z=t*t%p;while(z!==1n){z=z*z%p;j++}let b=powmod(c,1n<<Z(m-j-1),p);y=y*b%p;t=t*b%p*b%p;c=b*b%p;m=j}}
let M=p;for(let j=1;j<e;j++){let z=mod(-(y*y-d)/M*inv(mod(2n*y,p),p),p);y+=z*M;M*=p}if(mod(y*y-d,M))throw Error('modular root');return [y,M-y]}
function normFactors(value) {
  const factors=[];
  for (let p=2n; p*p<=value; p+=p===2n?1n:2n) {
    if (value%p!==0n) continue;
    let exponent=0;
    do { value/=p; exponent++; } while (value%p===0n);
    factors.push([p,exponent]);
  }
  if (value>1n) factors.push([value,1]);
  return factors;
}

function congruenceLines(d,k) {
  let lines=[[1n,0n]];
  for(const [p,e] of normFactors(k)) {
    const choices=[[1n,[0n]]];
    for(let j=1;j<=e;j++) {
      const m=p**BigInt(2*j), roots=modroots(d,p,2*j);
      if(roots.length) choices.push([m,roots]);
    }
    const next=[];
    for(const [n,z] of lines) for(const [m,roots] of choices) for(const t of roots) {
      const lift=m===1n?0n:mod((t-z)*inv(n,m),m);
      next.push([n*m,z+n*lift]);
    }
    lines=next;
  }
  return lines;
}

function boundedNorm(D,K,limit,root,congruenceLines,factor) {
 let norms=new Set([String(K)]),steps=0,lines=0;
 if(D===1n){let ds=[1n];for(let[p,e]of factor(K)){let a=[];for(let v of ds){let t=v;for(let i=0;i<=2*e;i++){a.push(t);t*=BigInt(p)}}ds=a;}for(let u of ds){let v=K*K/u;if(u>v||(u+v)%2n)continue;let H=(u+v)/2n;if(H<=limit)norms.add(String(H));}return {norms:[...norms].map(BigInt),steps,lines};}
 const s=root(D);
 for(let[m,z]of congruenceLines(D,K)){lines++;let g=K/root(m),p=-z,q=m,sign=1n,ap=0n,aa=1n,cp=1n,cc=0n;
 for(;;){steps++;let numerator=p+s+(q<0n?1n:0n),a=numerator/q;if(numerator%q!==0n&&(numerator<0n)!==(q<0n))a--;
 [ap,aa]=[aa,a*aa+ap];[cp,cc]=[cc,a*cc+cp];if(g*cc>limit)break;
 p=a*q-p;q=(D-p*p)/q;sign=-sign;if(q!==sign)continue;let H=g*(m*aa+z*cc);if(cc>0n&&H>0n&&H<=limit){if(H*H-D*(g*cc)**2n!==K*K)throw Error('norm');norms.add(String(H))}}}
 return {norms:[...norms].map(BigInt),steps,lines};
}

function resonantFiberSearch(T,boundDigits,lib){
 const {root,congruenceLines,originalClasses,factor}=lib,X=10n**BigInt(boundDigits),v=BigInt(T),z=64n*v*v-208n,A=(v*v-1n)/9n,E=(16n*A-1n)/9n,C=(z+135n)*(z*z+135n*z+3888n)/(648n**2n);
 const abc=[A,E,C],numbers=abc;const pairs=[[0,1],[0,2],[1,2]],rows=originalClasses(numbers);
 const hits=new Set(),cache=new Map();let steps=0,lines=0,norms=0,possible=0;
 for(let row of rows){const ds=row.ds.map(BigInt),fields=row.D.map(BigInt),i=0,[j,k]=pairs[i],key=fields[i].toString();const a=abc[j],b=abc[k],K=b-a,den=2n*a*b;
 if(!cache.has(key)){const r=boundedNorm(fields[i],K,den*X+a+b,root,congruenceLines,factor);cache.set(key,r.norms);steps+=r.steps;lines+=r.lines;norms+=r.norms.length;}
 for(let H of cache.get(key)){let u=H-a-b;if(u<=0||u%den!==0n)continue;let x=u/den;possible++;if(abc.every((c,j)=>{let f=1n+c*x;return f%ds[j]===0n&&root(f/ds[j])**2n===f/ds[j]}))hits.add(String(x));}}
 return {T,coefficients:numbers,decimalExponent:boundDigits,squareClasses:rows.length,fields:cache.size,continuedFractionLines:lines,continuedFractionSteps:steps,normCandidates:norms,inputCandidates:possible,marks:[...hits].map(BigInt).sort((u,v)=>u<v?-1:1).map(String)};}

function localSelmer(abc,Nfactor){
 const a=abc.map(BigInt),roots=[-a[1]*a[2],-a[0]*a[2],-a[0]*a[1]],bad=[...new Set([...abc,...abc.flatMap((u,i)=>abc.slice(i+1).map(v=>v-u))].flatMap(q=>Nfactor(q).map(([p])=>p)).concat([2n]))].sort((a,b)=>a<b?-1:a>b?1:0),cs=[-1n,...bad],width=2*cs.length,basis=[],all=[];
 function pv(v,p){let n=0;while(v%p===0n){v/=p;n++;}return n}
 function pow(a,k,p){let x=1n;while(k){if(k&1n)x=x*a%p;a=a*a%p;k>>=1n}return x}
 const dot=(v,w)=>{let k=v&w,d=0;while(k){d^=1;k&=k-1}return d};
 function put(x,b,w){for(let i=0;i<w;i++)if(x>>BigInt(i)&1n){if(b[i])x^=b[i];else{b[i]=x;return true}}return false}
 for(let p of [0n,...bad]){const P=BigInt(p),n=p===0n?1:p===2n?3:2,dim=p===0n?1:p===2n?3:2,lb=[],gens=[],witness=[];
 function cl(v){if(v===0n)throw Error('zero');if(!p)return v<0n?1:0;const t=pv(v,P);v/=P**BigInt(t);const u=(v%P+P)%P;if(p>2)return ((t&1)<<1)|(pow(u,(P-1n)/2n,P)===1n?0:1);
 let s=Number((v%8n+8n)%8n);return (t&1)<<2|(s===3||s===5?2:0)|(s===3||s===7?1:0);}
 function candidate(X,d){const sig=d.map(cl);if(sig[0]^sig[1]^sig[2])return;let y=sig[0]|sig[1]<<n;if(put(BigInt(y),lb,2*n)){gens.push(y);witness.push(String(X))}}
 for(let i=0;i<3;i++){let d=roots.map(v=>roots[i]-v);d[i]=d[(i+1)%3]*d[(i+2)%3];candidate('T'+i,d)}
 if(p===0n){let X=(roots[0]+roots[1])/2n;candidate(X,roots.map(v=>X-v));}else{let maxi=Math.max(...[roots[0]-roots[1],roots[0]-roots[2],roots[1]-roots[2]].map(r=>pv(r,P)));outer:for(let e=0;e<=maxi+8;e++)for(let r of [0n,...roots])for(let t=1;t<65;t++)for(let sign of [1n,-1n]){if(gens.length===dim)break outer;let X=r+P**BigInt(e)*BigInt(t)*sign,d=roots.map(v=>X-v);if(d.every(v=>v!==0n))candidate(X,d);}}
 if(gens.length!==dim)throw Error('local generation at '+p+': '+gens.length+' vs '+dim);const cols=[...cs.map(x=>cl(BigInt(x))),...cs.map(x=>cl(BigInt(x))<<n)],ind=[];
 for(let z=1;z<1<<(2*n);z++)if(gens.every(v=>dot(z,v)===0)){let m=0n;cols.forEach((v,i)=>{if(dot(z,v))m|=1n<<BigInt(i)});if(put(m,basis,width))ind.push(String(m))}all.push({p,gens,witness,ind});}
 return {abc,primes:bad,width,binaryRank:basis.filter(Boolean).length,rankUpper:width-basis.filter(Boolean).length-2,locals:all};
}

function lower3(abc,marks,root,limit=400){const [a,b,c]=abc.map(BigInt),A0=a*b*c,rs=[-b*c,-a*c,-a*b],M=[0n,...marks.map(BigInt)],points=M.map(x=>{let y=root((1n+a*x)*(1n+b*x)*(1n+c*x));if(y*y!==(1n+a*x)*(1n+b*x)*(1n+c*x))throw Error('off-curve');return [A0*x,A0*y]});let triple=null;const all=[];for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++)for(let k=j+1;k<M.length;k++)all.push({ix:[i,j,k],left:Array.from({length:26},(_,h)=>h+1),w:[]});let torsion=null;for(let p=5;p<=limit;p+=2){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))continue;const m=x=>(x%p+p)%p,r=rs.map(q=>m(Number(q%BigInt(p))));if(new Set(r).size!==3)continue;const aa=m(-r.reduce((x,y)=>x+y,0)),bb=m(r[0]*r[1]+r[1]*r[2]+r[2]*r[0]);const sq=new Map();for(let y=0;y<p;y++){let v=m(y*y);if(!sq.has(v))sq.set(v,[]);sq.get(v).push(y)}let E=[null];for(let x=0;x<p;x++){let val=m(m((x-r[0])*(x-r[1]))*(x-r[2]));for(let y of sq.get(val)??[])E.push([x,y])}if(E.length%3!==0){torsion??={p,order:E.length};continue}const inv=Array(p).fill(0);inv[1]=1;for(let x=2;x<p;x++)inv[x]=p-Math.floor(p/x)*inv[p%x]%p;const add=(u,v)=>{if(!u)return v;if(!v)return u;if(u[0]===v[0]&&m(u[1]+v[1])===0)return null;const s=u[0]===v[0]?m(m(3*u[0]*u[0]+2*aa*u[0]+bb)*inv[m(2*u[1])]):m((v[1]-u[1])*inv[m(v[0]-u[0])]);let x=m(s*s-aa-u[0]-v[0]);return [x,m(s*(u[0]-x)-u[1])]};const key=x=>x?x[0]*p+x[1]:-1;const cubes=new Set(E.map(x=>key(add(x,add(x,x)))));const P=points.map(pt=>pt.map(z=>m(Number(z%BigInt(p)))));for(let a of all){if(!a.left.length)continue;let left=a.left.filter(n=>{let x=null;for(let i=0;i<3;i++)for(let j=0;j<Math.floor(n/3**i)%3;j++)x=add(x,P[a.ix[i]]);return cubes.has(key(x))});if(left.length!==a.left.length)a.w.push({p,order:E.length,remaining:left.length});a.left=left;if(!left.length&&torsion){triple=a;break}}if(triple)break}if(!triple){triple=all.find(a=>!a.left.length&&torsion)}if(!triple)return null;return {points:triple.ix.map(i=>String(M[i])),witnesses:triple.w,no3Torsion:torsion}}


function realCertificate(config) {
function check(b,msg){if(!b)throw Error(msg);}
function abs(n){return n<0n?-n:n;}
function ceil(n,d){return (n+d-1n)/d;}
function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}
function dot(r,s){return r.reduce((v,n,i)=>v+n*s[i],0n);}

function gcd(a,b){a=abs(a);b=abs(b);while(b){const v=a%b;a=b;b=v;}return a;}
function rat(n,d=1n){check(d!==0n,'zero denominator');if(d<0n){n=-n;d=-d;}const h=gcd(n,d);return[n/h,d/h];}
function jacobian(roots) {
 const A=-roots[1]-roots[2],B=roots[1]*roots[2];
 function normalize(x,y,z){if(z<0n){z=-z;y=-y;}const g=gcd(x,z*z),s=isqrt(g);check(s*s===g&&y%(s*g)===0n,'weighted cancellation');return[x/g,y/(s*g),z/s];}
 function add(P,Q,xOnly=false){if(!P||!Q){const v=P||Q;return v&&xOnly?[v[0],v[2]*v[2]]:v;}
  const [x,y,z]=P,[u,v,w]=Q,z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,R=v*z2*z;let h,n,X,Y,Z;
  if(U===V){if(S===-R)return null;n=3n*x*x+2n*A*x*z2+B*z2*z2;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z2);if(xOnly)return[X,Z*Z];Y=n*(x*h*h-X)-y*h*h*h;}
  else{n=R-S;h=V-U;Z=h*z*w;X=n*n-h*h*(U+V+A*z2*w2);if(xOnly)return[X,Z*Z];Y=n*(U*h*h-X)-S*h*h*h;}
  return normalize(X,Y,Z);
 }
 function shift(x,t){const e=roots[t];if(!x)return[e,1n];const[n,d]=x,v=n-e*d;if(!v)return null;
  const u=e*v+d*(e-roots[(t+1)%3])*(e-roots[(t+2)%3]);return v>0n?[u,v]:[-u,-v];}
 return{add,shift};
}
function logs(M,precision){
 const T=10n**BigInt(precision),one=[T,T];
 const plus=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c/T,ceil(b*d,T)];
 const div=([a,b],[c,d])=>[a*T/d,ceil(b*T,c)];
 const squareRoot=([lo,hi])=>[isqrt(lo*T),isqrt(hi*T)+1n];
 function rf(args){
  let v=args.map(([n,d])=>[n*T/d,ceil(n*T,d)]);
  for(let i=0;i<45;i++){
   const [a,b,c]=v.map(squareRoot),lam=plus(mul(a,b),plus(mul(a,c),mul(b,c)));
   v=v.map(u=>{const [l,h]=plus(u,lam);return[l/4n,ceil(h,4n)];});
  }
  const mx=v.map(r=>r[1]).reduce((a,b)=>a>b?a:b),center=[mx,mx];
  const q=v.map(([l,h])=>div([mx-h,mx-l],center));const delta=q.map(r=>r[1]).reduce((a,b)=>a>b?a:b);
  check(2n*delta<T,'Taylor contraction');
  const terms=Math.ceil(precision/22)+5;
  let a=[one];
  for(const t of q){let power=one,beta=one;const h=[];
   for(let j=0;j<=terms;j++){h.push(mul(power,beta));power=mul(power,t);const n=BigInt(2*j+1),d=BigInt(2*j+2);beta=[beta[0]*n/d,ceil(beta[1]*n,d)];}
   const out=Array.from({length:terms+1},()=>[0n,0n]);
   for(let i=0;i<a.length;i++)for(let j=0;i+j<=terms;j++)out[i+j]=plus(out[i+j],mul(a[i],h[j]));a=out;
  }
  let total=[0n,0n];for(let j=0;j<=terms;j++){const d=BigInt(2*j+1);total=plus(total,[a[j][0]/d,ceil(a[j][1],d)]);}
  let tail=T;for(let j=0;j<=terms;j++)tail=ceil(tail*delta,T);total[1]+=8n*BigInt(terms+3)**2n*tail;
  return div(total,squareRoot(center));
 }

 const [zero,p,q]=M.roots,period=rf([[q,1n],[zero,1n],[q-p,1n]]).map(v=>2n*v);
 const signs=[],theta=M.gens.map(P=>{const [x,y,z]=M.op.add(P,P),d=z*z;signs.push(y>0n?1n:-1n);return div(rf(M.roots.map(e=>[x-e*d,d])),period);});
 return {precision,period,theta,signs};
}
function det(m){let r=m.map(row=>row.slice()),old=1n,sign=1n;
 for(let i=0;i<r.length-1;i++){let k=i;while(k<r.length&&!r[k][i])k++;if(k===r.length)return 0n;
  if(i!==k){[r[i],r[k]]=[r[k],r[i]];sign=-sign;}
  const p=r[i][i];for(let a=i+1;a<r.length;a++)for(let b=i+1;b<r.length;b++){const n=r[a][b]*p-r[a][i]*r[i][b];check(n%old===0n,'Bareiss');r[a][b]=n/old;}old=p;
 }return sign*r.at(-1).at(-1);
}
function gs(rows){
 const b=x=>abs(x).toString(2).length,top=Math.max(...rows.flat().map(b));const sf=x=>{if(x===0n)return 0;const sh=Math.max(0,b(x)-50);return(x<0n?-1:1)*Number(abs(x)>>BigInt(sh))*2**(sh-top);};
 const dp=(r,s)=>r.reduce((v,n,i)=>v+n*s[i],0);const v=[],mu=[],length=[];
 for(let i=0;i<rows.length;i++){const x=rows[i].map(sf),z=Array(rows.length).fill(0);
  for(let run=0;run<2;run++)for(let j=0;j<i;j++){const t=dp(x,v[j])/length[j];z[j]+=t;for(let k=0;k<x.length;k++)x[k]-=t*v[j][k];}
  const h=dp(x,x);check(h>0,'floating row rank');v.push(x);mu.push(z);length.push(h);
 }return {mu,length};
}
function lattice(angles,digits,heightDigits){const dim=angles.theta.length+1;
 const T=10n**BigInt(angles.precision),H=10n**BigInt(heightDigits);const u=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>i===j?1n:0n));
 let w,rows,rounds=0;
 for(let d=4;;d=Math.min(d+7,digits)){const C=10n**BigInt(d);w=angles.theta.map(([l,h])=>{const v=l*C/T;check(v===h*C/T,'rounding');return v;});
  rows=u.map(z=>[...z.slice(0,dim-1),dot(z.slice(0,dim-1),w)+z[dim-1]*C]);
  let k=1;while(k<dim){rounds++;let g=gs(rows);for(let j=k-1;j>=0;j--){const v=Math.round(g.mu[k][j]);if(!v)continue;check(Number.isSafeInteger(v),'integer proposal');for(const m of [rows,u])for(let s=0;s<dim;s++)m[k][s]-=BigInt(v)*m[j][s];g=gs(rows);}
   if(g.length[k]>=(.75-g.mu[k][k-1]**2)*g.length[k-1])k++;else{for(const m of [rows,u])[m[k],m[k-1]]=[m[k-1],m[k]];k=Math.max(k-1,1);}
  }if(d===digits)break;
 }
 check(abs(det(u))===1n,'unimodularity');
 const g=rows.map(r=>rows.map(s=>dot(r,s)));let prev=1n;
 for(let k=1;k<=dim;k++){const d=det(g.slice(0,k).map(r=>r.slice(0,k)));check(d>BigInt(dim*dim+dim-1)*H*H*prev,'Gram floor');prev=d;}
 return {scaleDigits:digits,heightDigits,weights:w.map(String),matrix:u.map(row=>row.map(String))};
}

function resonant(config){
 const [a,b,c]=config.abc.map(BigInt), p=(b-a)*c,q=b*(c-a),roots=[0n,p,q],abc=a*b*c;
 const U=(1n+p*q)**2n+4n*(p+1n)*(q+1n), delta=16n*(p*q*(q-p))**2n;
 const gens=config.x.map(BigInt).map(x=>{const z=abc*x+b*c,y=isqrt(z*(z-p)*(z-q));check(y*y===z*(z-p)*(z-q),'marked generator');return[z,y,1n]});
 check(delta<10n**(config.extended?180n:155n)&&U<10n**(config.extended?118n:104n)&&gens.every(P=>P[0]<10n**82n),'height bounds');
 let bad;for(const ell of [2n,3n,5n,7n,11n,13n,17n,19n,23n]){let v=delta,n=0;while(v%ell===0n){n++;v/=ell;}if(n%12){bad=[ell.toString(),n];break;}}check(bad,'bad prime');
 const M={roots,gens,op:jacobian(roots)},angles=logs(M,2310),scale=10n**2310n,per=10n**(config.extended?16n:13n);
 check(per*angles.period[0]>scale,'real period');
 const tiers=[];
 for(const [digits,heightDigits] of [[2225,550],[510,123]]){
  const C=10n**BigInt(digits),H=10n**BigInt(heightDigits);
  const cert=lattice(angles,digits,heightDigits),w=cert.weights.map(BigInt),u=cert.matrix.map(r=>r.map(BigInt));
  check(abs(det(u))===1n,'unimodular');
  const basis=u.map(r=>[...r.slice(0,3),dot(r.slice(0,3),w)+C*r[3]]), gram=basis.map(r=>basis.map(s=>dot(r,s)));
  let previous=1n;const bits=[];for(let i=0;i<4;i++){const next=det(gram.slice(0,i+1).map(r=>r.slice(0,i+1)));check(next>19n*H*H*previous,'Gram-Schmidt');previous=next;bits.push(next.toString(2).length);}
  const upper=q+(2n*10n**62n*per*C/H)**2n;tiers.push({...cert,gramDeterminantBits:bits,ZupperDecimalDigits:upper.toString().length});
 }
 return {T:config.T,generators:gens.map(P=>P.map(String)),roots:roots.map(String),bad,period:angles.period.map(String),theta:angles.theta.map(r=>r.map(String)),signs:angles.signs.map(Number),precision:angles.precision,tiers};
}

return resonant(config);
}

const serialize = value => JSON.stringify(value, (_, v) => typeof v === "bigint" ? v.toString() : v, 2);
function smallGoodOrder(roots,prime) {
  const P=BigInt(prime), [p,q]=roots;
  if(p*q*(q-p)%P===0n)throw Error('bad reduction at '+prime);
  const residues=Array.from({length:prime},()=>0);
  for(let y=0;y<prime;y++)residues[y*y%prime]++;
  let order=1;
  for(let x=0;x<prime;x++){
    const n=BigInt(x), value=Number(((n*(n-p)*(n-q))%P+P)%P);
    order+=residues[value];
  }
  return {p:prime,order};
}
function computeStudy(extended = false) {
  const ranks = [], bounds = [], logarithms = [];
  for (let T = extended ? 2045 : 468; T <= (extended ? 5100 : 2050); T++) {
    if ((16 * (T % 81) ** 2 - 25) % 81 !== 0) continue;
    const v = BigInt(T), z = 64n * v * v - 208n;
    const a = (v*v-1n)/9n, b = (16n*a-1n)/9n;
    const c = (z+135n)*(z*z+135n*z+3888n)/(648n**2n);
    const abc = [a,b,c], t = z/9n;
    const marks = [9n,t,4n*(t+2n),(t+6n)*(t+8n)*(t+14n)];
    const rank = localSelmer(abc,primesOf);
    const independent = rank.rankUpper === 3 ? lower3(abc,marks,root) : null;
    ranks.push({T,marks,...rank,independent});
    const bound = resonantFiberSearch(T,1000,{root,congruenceLines,originalClasses,factor:primesOf});
    bounds.push(bound);
    if (rank.rankUpper !== 3) continue;
    if (!independent || independent.points.length !== 3) throw Error("rank lower at "+T);
    const candidates=[...independent.witnesses,independent.no3Torsion];
    if(T===4393)candidates.push(smallGoodOrder([c*(b-a),b*(c-a)],41));
    const pair=candidates.flatMap(l=>candidates.map(r=>[l,r])).find(([l,r])=>l.p!==r.p && gcd(BigInt(l.order),BigInt(r.order))===4n && l.order % r.p && r.order % l.p);
    if(!pair)throw Error("torsion not certified for "+T);
    const [l,r]=pair;
    if (gcd(BigInt(l.order),BigInt(r.order)) !== 4n || l.order % r.p === 0 || r.order % l.p === 0)
      throw Error("torsion reduction at "+T);
    if (serialize(bound.marks) !== serialize(marks.map(String))) throw Error("bounded points at "+T);
    if (b*(c-a) >= 10n**(extended?32n:26n) || b*(c-a) >= 2n*a*(c-b)) throw Error("period ratio at "+T);
    logarithms.push(realCertificate({T,abc,x:independent.points,extended}));
  }
  if (ranks.length !== (extended?75:39) || logarithms.length !== (extended?17:10)) throw Error("coverage");
  return {ranks,bounds,logarithms};
}

if (process.argv.includes('--through-5100')) {
  const {readFileSync}=await import('node:fs');
  const read = filename => JSON.parse(readFileSync(new URL(filename,import.meta.url),'utf8'));
  const {ranks,bounds,logarithms}=computeStudy(true);
  if(serialize({ranks,bounds})!==serialize(read('further-ranks-and-bounds.json')) ||
     serialize(logarithms)!==serialize(read('further-logarithms.json'))) throw Error('Receipt mismatch');
  console.log(serialize({specializations:ranks.length,complete:logarithms.length,
    continuedFractionSteps:bounds.reduce((n,r)=>n+r.continuedFractionSteps,0)}));
} else {
  console.log(serialize(computeStudy()));
}
