import {readFileSync} from 'node:fs';
function edwardsBox(H,K,first=1,last=H){
 if(H**2*K**4>Number.MAX_SAFE_INTEGER)throw Error('integer range');const rows=[];let examined=0,checks=0,hist={};const g=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 for(let den=first;den<=last;den++)for(let n=1;n<=H;n++){if(n===den||g(n,den)>1)continue;examined++;let v=[];
 for(let k=2;k<=K;k++){const k2=k*k,term=(n*k2-den)*den*(k2-1);if(term<=0)continue;checks++;const r=Math.floor(Math.sqrt(term));if(r*r===term)v.push(k);}
 hist[v.length]=(hist[v.length]||0)+1;if(v.length>=3)rows.push([n,den,v]);
 }return{H,K,first,last,examined,checks,hist,rows};
}
const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function groupEngine(es){
 const roots=es.map(BigInt),a2=-roots.reduce((x,y)=>x+y),a4=roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2],tors=[null,...roots.map(e=>[R(e),R(0n)])];
 function plus(P,Q){if(!P)return Q;if(!Q)return P;const[x,y]=P,[X,Y]=Q;let m;if(!cmp(x,X)){if(cmp(y,Y)||!y[0])return null;m=div(add(add(mul(R(3n),sq(x)),mul(R(2n*a2),x)),R(a4)),mul(R(2n),y));}else m=div(sub(y,Y),sub(x,X));const z=sub(sub(sub(sq(m),R(a2)),x),X);return[z,sub(mul(m,sub(x,z)),y)];}
 const inv=p=>p?[p[0],neg(p[1])]:p;
 const xy=p=>p?p.map(q=>q.join('/')).join(','):'O';
 function hh(P){if(!P)return[];let r=[];for(const e of roots){const q=sub(P[0],R(e));if(q[0]<0n||root(q[0])**2n!==q[0]||root(q[1])**2n!==q[1])return[];r.push(R(root(q[0]),root(q[1])));}const H=[];for(let id=0;id<8;id++){const [a,b,c]=r.map((v,i)=>id>>i&1?neg(v):v);if(cmp(mul(a,mul(b,c)),neg(P[1])))continue;const q=add(add(mul(a,b),mul(a,c)),mul(b,c)),x=add(P[0],q),y=sub(neg(P[1]),mul(q,add(a,add(b,c)))),Z=[x,y];if(xy(plus(Z,Z))!==xy(P))throw Error('half');H.push(Z);}return H;}
 const height=P=>P?Math.max(abs(P[0][0]).toString(2).length,P[0][1].toString(2).length):0;
 function known(gs,rad){const seen=new Set;const rows=gs.map(P=>{let q=null,w=[];for(let i=1;i<=rad;i++){q=plus(q,P);w.push(q);}return w;});
 function visit(P,start,rem){for(const t of tors){const q=plus(P,t);seen.add(q?q[0].join('/'):'O');}if(!rem)return;for(let i=start;i<gs.length;i++)for(let j=1;j<=rem;j++){visit(plus(P,rows[i][j-1]),i+1,rem-j);if(P)visit(plus(P,inv(rows[i][j-1])),i+1,rem-j);}}visit(null,0,rad);return seen;}
 function reduce(inputs){let gs=[],covered=known([],0),replaced=[],discarded=0;
 for(const P of inputs){if(!P||covered.has(P[0].join('/'))){discarded++;continue;}if(gs.length>=8)continue;gs.push(P);covered=known(gs,3);}
 for(let round=0;round<16&&gs.length;round++){let selected;const L=gs.length;
 for(let mask=1;mask<1<<L;mask++){let S=null,sel=[];for(let i=0;i<L;i++)if(mask>>i&1){S=plus(S,gs[i]);sel.push(i);}const pivot=sel.sort((i,j)=>height(gs[j])-height(gs[i]))[0];
 for(let t=0;t<4;t++){const p=plus(S,tors[t]);if(!p){selected={mask,t,pivot,half:null,gain:100000};break;}for(const H of hh(p)){const gain=height(gs[pivot])-height(H);
 if(gain>0&&(!selected||gain>selected.gain))selected={mask,t,pivot,half:H,gain};}}if(selected?.gain===100000)break;}
 if(!selected)break;const {mask,t,pivot,half,gain}=selected;replaced.push([mask,t,pivot,gain]);if(half)gs[pivot]=half;else gs.splice(pivot,1);
 }
 return{basis:gs.map(P=>P.map(q=>q.join('/'))),discarded,replaced};
 }
 return{plus,hh,known,reduce};}function edwardsModel(record){
 const [n,b,ks]=record;let rem=b,sf=1;for(let p=2;p*p<=rem;p++){let v=0;while(rem%p===0){rem/=p;v++;}if(v%2)sf*=p;}sf*=rem;
 const L=root(BigInt(b*sf)),A=R(L),s=R(BigInt(n),BigInt(b)),roots=[0,b*sf,n*sf].sort((x,y)=>x-y).map(String);
 const pts=ks.map(k=>{const x=R(1n,BigInt(k*k)),y2=mul(x,mul(sub(x,R(1n)),sub(x,s)));if(y2[0]<=0n||root(y2[0])**2n!==y2[0]||root(y2[1])**2n!==y2[1])throw Error('point');return[mul(sq(A),x),mul(mul(sq(A),A),R(root(y2[0]),root(y2[1])))];});
 const E=groupEngine(roots);return{d:s.map(String),ind:ks,roots,original:pts.map(P=>P.map(x=>x.join('/'))),...E.reduce(pts)};
}



function buildRationalPointPool(rootValues, coordinates, radius, extraCoordinates=[]) {
  const roots = rootValues.map(BigInt);
  const a2 = -roots.reduce((sum,x) => sum+x,0n);
  const a4 = roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2];
  const a6 = -roots[0]*roots[1]*roots[2];
  const parse = value => {
    const parts = String(value).split('/').map(BigInt);
    if (parts.length<1 || parts.length>2) throw Error('Expected a rational coordinate');
    return R(parts[0],parts.length===1 ? 1n : parts[1]);
  };
  const curve = x => add(add(mul(sq(x),x),mul(R(a2),sq(x))),add(mul(R(a4),x),R(a6)));
  const generators = coordinates.map(point => point.map(parse));
  const extras = extraCoordinates.map(point => point.map(parse));
  for (const [x,y] of [...generators,...extras]) {
    if (cmp(sq(y),curve(x))) throw Error('Source point identity');
  }
  function plus(P,Q) {
    if (!P) return Q;
    if (!Q) return P;
    const [x,y] = P;
    const [u,v] = Q;
    let slope;
    if (!cmp(x,u)) {
      if (cmp(y,v) || !y[0]) return null;
      slope = div(add(add(mul(R(3n),sq(x)),mul(R(2n*a2),x)),R(a4)),mul(R(2n),y));
    } else {
      slope = div(sub(y,v),sub(x,u));
    }
    const z = sub(sub(sub(sq(slope),R(a2)),x),u);
    return [z,sub(mul(slope,sub(x,z)),y)];
  }
  const points = new Map();
  function record(P) {
    if (!P) return;
    const [x,y] = P;
    if (cmp(sq(y),curve(x))) throw Error('Generated point identity');
    points.set(String(x),x);
    for (let i=0; i<3; i++) {
      const e = R(roots[i]);
      const denominator = sub(x,e);
      if (!denominator[0]) continue;
      const product = R((roots[i]-roots[(i+1)%3])*(roots[i]-roots[(i+2)%3]));
      const translated = add(e,div(product,denominator));
      points.set(String(translated),translated);
    }
  }
  const multiples = generators.map(base => {
    const row = [null];
    for (let n=1; n<=radius; n++) row.push(plus(row[n-1],base));
    return row;
  });
  let words = 0;
  function visit(P,remaining,start) {
    if (P) { record(P); words++; }
    for (let i=start; i<generators.length; i++) {
      for (let n=1; n<=remaining; n++) {
        const Q = multiples[i][n];
        if (!Q) continue;
        visit(plus(P,Q),remaining-n,i+1);
        if (P) visit(plus(P,[Q[0],neg(Q[1])]),remaining-n,i+1);
      }
    }
  }
  for (const point of extras) record(point);
  visit(null,radius,0);
  const values = [...points.values()].sort(cmp);
  return {roots,values,words,generatorCount:generators.length,extraCount:extras.length};
}

function actualCharts(pool){
 const roots=pool.roots.slice().sort((a,b)=>a<b?-1:1);const e=roots[0],unit=gcd(roots[1]-e,roots[2]-e),p=(roots[1]-e)/unit,q=(roots[2]-e)/unit;
 const all=pool.values.map(([n,d])=>R(n-e*d,d*unit));const v=all.filter(([n,d])=>n>2n*q*d&&q*(q-p)*d*d<p*n);
 const rg=(a,b)=>R(gcd(a[0],b[0]),lcm(a[1],b[1]));const origins=new Map,hits=[],seen=new Set;let tests=0,candidates=0,max=0;
 for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++){
  const g=rg(v[i],v[j]),h=rg(sub(v[i],R(p)),sub(v[j],R(p))),ng=(g[0]-1n)/(q*g[1]),nh=(h[0]-1n)/((q-p)*h[1]);if(ng<1n||nh<1n)continue;candidates++;
  const use=ng<=nh,kmax=use?ng:nh,base=use?g:h,off=use?0n:p;if(kmax>10000000n)throw Error('pair quotient enumeration exceeds 10 million');for(let k=1n;k<=kmax;k++){tests++;const O=add(R(off),div(base,R(k))),key=O.join('/');if(seen.has(key))continue;seen.add(key);const [a,b]=O,dd=[a,a-p*b,a-q*b];if(dd[2]<=0n)throw Error('origin');const step=dd.reduce(lcm,1n),abc=dd.map(x=>step/x);const marks=[];
  for(const [n,d]of v){const f=n*b-a*d,t=d*step;if(f<=0n||f%t)continue;const x=f/t,y2=abc.reduce((s,c)=>s*(1n+c*x),1n),y=root(y2);if(y*y!==y2)continue;marks.push([String(x),String(y)]);}
  if(marks.length>=2){marks.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);hits.push({abc:abc.map(String),origin:key,marks});max=Math.max(max,marks.length);}
 }}
 return{candidates,tests,origins:seen.size,atLeastTwo:hits,max};
}function project(record){const row=edwardsModel(record),r=row.basis.length<=2?18:row.basis.length===3?12:row.basis.length===4?7:5;
 const pool=buildRationalPointPool(row.roots,row.basis,r),charts=actualCharts(pool);
 return{d:row.d,ks:row.ind,roots:row.roots,basis:row.basis,r,words:pool.words,coords:pool.values.length,tests:charts.tests,actual:charts.atLeastTwo};
}

function primeTable(limit) {
  const smallest = new Int32Array(limit + 2);
  const primes = [];
  for (let p = 2; p <= limit + 1; p++) {
    if (smallest[p]) continue;
    smallest[p] = p;
    if (p <= limit) primes.push(p);
    for (let j = p*p; j <= limit+1; j += p) {
      if (!smallest[j]) smallest[j] = p;
    }
  }
  return {smallest, primes};
}

function factorOrder(order, smallest) {
  const primes = [];
  let largestPower = 1;
  while (order > 1) {
    const p = smallest[order];
    let power = 1;
    while (order % p === 0) {
      order /= p;
      power *= p;
    }
    primes.push(p);
    largestPower = Math.max(largestPower, power);
  }
  return {primes, largestPower};
}

function inverse(a, p) {
  let b=p, u=1, v=0;
  while (b) {
    const q=Math.floor(a/b);
    [a,b]=[b,a-q*b];
    [u,v]=[v,u-q*v];
  }
  return (u%p+p)%p;
}

function isSquare(value, p) {
  if (value===0) return true;
  let n=(p-1)/2, res=1;
  while (n) {
    if (n%2) res=res*value%p;
    value=value*value%p;
    n=Math.floor(n/2);
  }
  return res===1;
}

// Arithmetic in F_p[sqrt(d)]. The prime cap keeps every intermediate below 2^53.
function powerUnit(p,d,P,Q,n) {
  let u=1,v=0;
  while(n) {
    if(n%2) [u,v]=[(u*P+(v*Q%p)*d)%p,(u*Q+v*P)%p];
    [P,Q]=[(P*P+(Q*Q%p)*d)%p,(2*P*Q)%p];
    n=Math.floor(n/2);
  }
  return [u,v];
}



function unit(d){let s=root(d),p=0n,q=1n,t=s,A=1n,B=0n,C=0n,H=1n;for(;;){[A,B]=[A*t+B,A];[C,H]=[C*t+H,C];p=t*q-p;q=(d-p*p)/q;if(q===1n&&A*A-d*C*C===1n)return [A,C];t=(s+p)/q}}
function powmod(a,b,p){let v=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)v=v*a%p;return v}

function integerEdwards(N,B,cap=40000,stageCap=390) {
 const sf=x=>{let u=1;for(let p=2;p*p<=x;p++){let count=0;while(x%p===0){x/=p;count++;}if(count%2)u*=p;}return u*x;};
 const factors=x=>{let f=[];for(let p=2;p*p<=x;p++)if(x%p===0){f.push(p);while(x%p===0)x/=p;}if(x>1)f.push(x);return f;};
 const base=sf(B),es=factors(base*Math.abs(N-B)).reduce((s,p)=>s.concat(s.map(e=>e*p)),[1]).filter(e=>e>1);
 const p=base*N,q=base*B,disc=3n**12n*(BigInt(p)*BigInt(q)*BigInt(p-q))**2n;
 if(disc<=0n||disc>=10n**49n||Math.abs(81*p*q-27*(p+q)**2)>1e17)throw Error('height use');const bound=10n**145n;
 const {primes,smallest}=primeTable(cap),cases=[],hits=new Set,errors=[];
 for(const e of es){const f=sf(base*e);
  const moduli=[64,81,25,49,121,169,289,361,529,...factors(e*f*Math.abs(N-B)).filter(p=>p>23&&p<350).map(p=>p)];
  let bad=0;for(const m of moduli){const first=new Uint8Array(m),last=new Uint8Array(m);for(let z=0;z<m;z++){first[((e%m)*z%m)*z%m]=1;last[((f%m)*z%m)*z%m]=1;}let ok=false;for(let k=0;k<m;k++){const x=k*k%m;if(first[(m+x-1)%m]&&last[(((N%m)*x-B)%m+m)%m]){ok=true;break;}}if(!ok){bad=m;break;}}
  if(bad){cases.push([e,f,'local',bad]);continue;}
  const D=BigInt(e),[uu,vv]=unit(D),buckets=Array.from({length:stageCap+1},()=>[]);
  for(const p of primes){if(p===2||e%p===0||f%p===0)continue;
   const d=e%p,P=Number(uu%BigInt(p)),Q=Number(vv%BigInt(p)),chi=isSquare(d,p)?1:-1;let order=p-chi;
   for(const v of factorOrder(order,smallest).primes)while(order%v===0){const z=powerUnit(p,d,P,Q,order/v);if(z[0]!==1||z[1]!==0)break;order/=v;}
   const st=factorOrder(order,smallest).largestPower;if(st<=stageCap)buckets[st].push([p,d,P,Q,order]);
  }
  let L=1n,live=[0n],largest=1,effort=0,done=false;
  for(let h=1;h<=stageCap;h++){const g=h>1?smallest[h]:1;let r=h;while(r>1&&r%g===0)r/=g;
   if(h>1&&r===1){const prev=L;L*=BigInt(g);if(g*live.length>120000){errors.push([e,'allocation',h,live.length]);break;}const next=[];for(const k of live)for(let j=0;j<g;j++){const v=k+BigInt(j)*prev;if(v<bound)next.push(v);}live=next;}
   for(const [p,d,P,Q,o] of buckets[h]){if(!live.length)break;const memo=new Map,order=BigInt(o),n=N%p,b=B%p,c=f%p;
    live=live.filter(j=>{effort++;const r=Number(j%order);if(!memo.has(r)){const z=powerUnit(p,d,P,Q,r)[0],v=(c*((n*(z*z%p)-b+p*p)%p))%p;memo.set(r,isSquare(v,p));}return memo.get(r);});}
   largest=Math.max(largest,live.length);
   if(!live.length||L>=bound){
    const exactExclusions=[];
    live=live.filter(j=>{
      if(j<=2000n)return true;
      for(const p of primes){
        if(p===2||e%p===0||f%p===0)continue;
        const d=e%p,period=p-(isSquare(d,p)?1:-1);
        const z=powerUnit(p,d,Number(uu%BigInt(p)),Number(vv%BigInt(p)),Number(j%BigInt(period)))[0];
        const value=((f%p)*(((N%p)*(z*z%p)-B%p+p*p)%p))%p;
        if(!isSquare(value,p)){exactExclusions.push([String(j),p,value]);return false;}
      }
      return true;
    });if(live.some(x=>x>2000n)){errors.push([e,'large exact',h,live.map(String)]);break;}
    const res=[];for(const j of live){let z=1n,w=0n;for(let i=0n;i<j;i++)[z,w]=[uu*z+D*vv*w,vv*z+uu*w];const V=BigInt(N)*z*z-BigInt(B);if(z<2n||V<=0n||V%BigInt(f)||root(V/BigInt(f))**2n!==V/BigInt(f))continue;res.push([String(j),String(z)]);hits.add(String(z));}
    const tst=[e,f,'pell',h,String(L),effort,largest,res];if(exactExclusions.length)tst.push(exactExclusions);cases.push(tst);done=true;break;
   }
  }if(!done&&!errors.some(v=>v[0]===e))errors.push([e,'insufficient stages',stageCap,live.length]);
 }
 return{parameter:[N,B],bound:String(bound),cases,errors,ks:[...hits].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1)};
}

const saved=JSON.parse(readFileSync(new URL('./rich-131.json',import.meta.url),'utf8'));
const same=(left,right)=>JSON.stringify(left)===JSON.stringify(right);
const args=process.argv.slice(2),mode=args[0]||'all',index=args[1]===undefined?null:Number(args[1]);
if(!['box','rows','all'].includes(mode)||index!==null&&(!Number.isInteger(index)||index<0||index>=saved.rows.length))throw Error('usage: [all|box|rows] [0..130]');
if(mode!=='rows'){
 const b=edwardsBox(3000,128);const sorted=b.rows.sort((a,b)=>b[2].length-a[2].length||a[1]-b[1]||a[0]-b[0]);
 if(!same({parameters:b.examined,tests:b.checks,hist:b.hist},saved.box)||!same(sorted,saved.rows.map(r=>[...r.parameter,r.original.ks])))throw Error('parameter census');
}
if(mode!=='box')for(const [i,s]of saved.rows.entries()){
 if(index!==null&&index!==i)continue;
 const [n,b]=s.parameter,math=integerEdwards(n,b,65000,390);
 if(math.errors.length)throw Error('incomplete class '+JSON.stringify([i,math.errors]));
 const fields=math.cases.map(([e,f,t,...v])=>t==='local'?[e,f,t,v[0]]:[e,f,t,v[4]]);
 if(!same(fields,s.fields)||!same(math.ks,s.fullIndices))throw Error('index classification '+i);
 if(!same(project([n,b,s.original.ks]),s.original))throw Error('original group charts '+i);
 if(s.enlarged&&!same(project([n,b,s.fullIndices.map(Number)]),s.enlarged))throw Error('expanded group charts '+i);
}
console.log(JSON.stringify({mode,index,parameters:saved.box.parameters,rich:saved.rows.length,full:saved.totals.fullIndices}));
