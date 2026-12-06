import {createHash} from 'node:crypto';
function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }
function sector(B,k,s) {
  if (B<2n || k<1n || s<k+2n || s*s!==1n+B*k*k) throw Error("invalid sector");
  const W=(B-1n)*k, u=(s-k)**2n-1n, v=(s+k)**2n-1n;
  if (u*v!==k*k*(W*W-4n)) throw Error("norm");
  return {B,k,s,W,u,v};
}
function coefficients({B,W},bound) {
  const out=[0n];
  for (let next of [1n,B]) {
    let prev=0n;
    while (next<=bound) {
      out.push(next);
      [prev,next]=[next,(W*W-2n)*next-prev+B+1n];
    }
  }
  return out.sort((a,b)=>a>b?1:a<b?-1:0);
}
function signedRootOrbit({B,k,W,u,v},bound) {
  const out=[0n];
  for (const sign of [-1n,1n]) {
    let p=1n,q=1n;
    for(;;) {
      const P=W*p+sign*(u/k)*q, Q=sign*(v/k)*p+W*q;
      if(P%2n||Q%2n) throw Error("nonintegral root");
      p=P/2n; q=Q/2n;
      if ((p*p-1n)%u) throw Error("nonintegral coefficient");
      const c=(p*p-1n)/u;
      if(q*q!==1n+v*c) throw Error("root norm");
      if(c>bound)break;
      out.push(c);
    }
  }
  return out.sort((a,b)=>a>b?1:a<b?-1:0);
}
function same(a,b) { return a.length===b.length&&a.every((x,i)=>x===b[i]); }
function delta3(count){
 const seeds=[];for(let n=1n;n<=13n;n++){
  const d=57n*n*n-128n;if(d<0n)continue;const z=isqrt(d);if(z*z===d)for(const w of [-z,z])seeds.push([w,n]);
 }
 const streams=[],rows=[];
 for(let i=0;i<seeds.length;i++){
  let [z,n]=seeds[i],offset=null;
  for(let j=0;j<2;j++){if((z%57n+57n)%57n===29n){offset=j;break}[z,n]=[151n*z+1140n*n,20n*z+151n*n]}
  if(offset===null)continue;
  const seed=seeds[i].map(String), marks=[];
  while(marks.length<count){
   if(z>10n){
    const U=(z-10n)/19n,T=(4n*U+5n)/3n,r=(n-U)/2n,A=T-r,B=T+U+r;
    const R=4n*U+3n,V=4n*T*(T*U+1n),C=A+B+A*B*R,g=gcd(A,B);
    if(r*r!==A*U+1n||U%3n!==1n||96n%g||gcd(g,C)!==g||A<=0n||A>=B||B>=C)throw Error("Pell source");
    const abc=[A/g,B/g,C/g],heights=new Set([g*U,g*V,g*R]);
    for(const x0 of [1n,31n,145n,4n*(U-1n)**2n+1n,(U-2n)*(U*U-3n*U+1n)]){
     if(x0>0n&&square((1n+A*x0)*(1n+B*x0)*(1n+C*x0)))heights.add(x0*g);
    }
    for(const x of heights)if(!square(abc.reduce((v,a)=>v*(1n+a*x),1n)))throw Error("mark");
    const row={seed,offset,index:marks.length,U:String(U),g:String(g),abc:abc.map(String),marks:[...heights].map(String)};
    rows.push(row);marks.push(String(U));
   }
   [z,n]=[45601n*z+344280n*n,6040n*z+45601n*n];
  }
  streams.push({seed,offset,first:marks.slice(0,4)});
 }
 return {seeds:seeds.map(v=>v.map(String)),streams,rows};
}function qcurve(A,B,C){
 const K=A*B*C,roots=[-A*B,-A*C,-B*C],S=-(roots[0]+roots[1]+roots[2]),T=roots[0]*roots[1]+roots[1]*roots[2]+roots[2]*roots[0],V=-roots[0]*roots[1]*roots[2];
 function rat(n,d=1n){if(!d)throw Error('denominator');const g=gcd(n,d);return d>0n?[n/g,d/g]:[-n/g,-d/g]}
 function plus(a,b){return rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
 function minus(a,b){return rat(a[0]*b[1]-b[0]*a[1],a[1]*b[1])}
 function times(a,b){return rat(a[0]*b[0],a[1]*b[1])}
 function div(a,b){return rat(a[0]*b[1],a[1]*b[0])}
 function root(a){if(a[0]<0n)return null;const n=isqrt(a[0]),d=isqrt(a[1]);return n*n===a[0]&&d*d===a[1]?[n,d]:null}
 function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}
 function yval(x){return roots.reduce((m,e)=>times(m,minus(x,rat(e))),rat(1n))}
 function point(x){const y=root(yval(x));return y?[x,y]:null}
 function neg(P){return P?[P[0],[-P[1][0],P[1][1]]]:null}
 function add(P,Q){
  if(!P)return Q;if(!Q)return P;const [x,y]=P,[z,w]=Q;let slope;
  if(eq(x,z)){if(eq(y,neg(Q)[1]))return null;slope=div(plus(plus(times(rat(3n),times(x,x)),times(rat(2n*S),x)),rat(T)),times(rat(2n),y))}
  else slope=div(minus(w,y),minus(z,x));
  const xx=minus(minus(minus(times(slope,slope),rat(S)),x),z),yy=minus(times(slope,minus(x,xx)),y);
  return [xx,yy];
 }
 function half(P){
  if(!P)return [];const x=P[0],rs=roots.map(e=>root(minus(x,rat(e))));if(rs.some(z=>!z))return [];
  const out=[];
  for(const s of [-1n,1n])for(const t of [-1n,1n]){
   const [p,r0,h0]=rs,r=times(rat(s),r0),h=times(rat(t),h0);
   const xx=plus(x,plus(times(p,r),plus(times(p,h),times(r,h)))),Q=point(xx);if(!Q)throw Error("bad half");
   const d=add(Q,Q);if(!d||!eq(d[0],x))throw Error("bad double");
   out.push(eq(d[1],P[1])?Q:neg(Q));
  }
  return out;
 }
 return {K,roots,rat,minus,plus,times,div,eq,root,point,add,neg,half};
}
function sourceRank(){
 const e=qcurve(5n,24n,3749n),z=[0,7,3432,31,1,145].map(x=>e.point(e.rat(e.K*BigInt(x))));
 const primes=new Set();for(let i=0;i<3;i++)for(let j=0;j<i;j++){let a=e.roots[i]-e.roots[j];if(a<0n)a=-a;for(let p=2n;p*p<=a;p+=p===2n?1n:2n){if(a%p)continue;primes.add(p);while(a%p===0n)a/=p}if(a>1n)primes.add(a)}
 const ps=[...primes],bs=ps.length+1;
 function squareclass(x){let [a,b]=x,m=0n;if(a<0n){a=-a;m=1n}for(let j=0;j<ps.length;j++){
  const p=ps[j];let h=0;while(a%p===0n){a/=p;h++}while(b%p===0n){b/=p;h++}if(h%2)m|=1n<<BigInt(j+1)
 }if(!square(a)||!square(b))throw Error('extra prime outside bad support');return m}
 function image(P){if(!P)return 0n;let res=0n;for(let i=0;i<2;i++){
  let d=e.minus(P[0],e.rat(e.roots[i]));if(!d[0])d=e.rat(e.roots.filter((_,j)=>j!==i).reduce((s,r)=>s*(e.roots[i]-r),1n));
  res|=squareclass(d)<<BigInt(i*bs);
 }return res}
 const tors=e.roots.slice(0,2).map(x=>e.point(e.rat(x)));
 const gens=[...tors,z[0],z[3],e.half(e.add(z[1],e.neg(z[0])))[0],e.half(e.add(z[2],e.neg(z[0])))[0]];
 const space=new Map([[0n,0]]);
 function include(P,i){const v=image(P);if(space.has(v))return false;for(const [s,k]of [...space])space.set(s^v,k|(1<<i));return true}
 const base=[...tors,z[0],gens[4],gens[5]],log=[];
 function key(P){return P?P.map(q=>q.join('/')).join(':'):'O'}
 function sat(initial){
  const V=initial.slice(),steps=[];
  for(let it=0;it<80;it++){
   const span=new Map([[0n,0]]);let dep=0;
   for(let j=0;j<V.length;j++){const m=image(V[j]);if(span.has(m)){dep=(1<<j)|span.get(m);break}for(const [w,k]of [...span])span.set(w^m,k|(1<<j))}
   if(!dep)return {generators:V,steps,span};
   const indices=V.map((_,i)=>i).filter(i=>dep&(1<<i)),free=indices.filter(i=>i>=2);if(!free.length)throw Error('torsion generator issue');
   let best=null;
   for(let signs=0;signs<1<<(free.length-1);signs++){
    let P=null;for(const j of indices)P=e.add(P,(j>=2&&(signs&(1<<free.indexOf(j))))?e.neg(V[j]):V[j]);
    if(!P){best={v:null,replace:free.at(-1),score:-1,signs};break}
    if(!P[1][0]){const tbits=tors.findIndex(T=>e.eq(T[0],P[0]));if(tbits>=0)throw Error('unexpected torsion kernel');}
    const halves=e.half(P);if(!halves.length)throw Error('kummer marked divisible but no half');for(const H of halves){
     const l=key(H).length;for(const j of free){
      const score=l-key(V[j]).length;if(!best||score<best.score)best={v:H,replace:j,score,signs};
     }
    }
   }
   if(!best)throw Error('no descent');steps.push({dep,signs:best.signs,replace:best.replace,score:best.score,point:key(best.v)});
   if(!best.v)V.splice(best.replace,1);else V[best.replace]=best.v;
  }
  throw Error('saturation budget');
 }
 const A=sat(base),B=sat([...A.generators,z[4],z[5]]);
 return {genericCount:A.generators.length-2,genericSpanSize:A.span.size,genericSteps:A.steps,extra:z.slice(4).map(p=>A.span.has(image(p))),wholeCount:B.generators.length-2,wholeSteps:B.steps,gens:A.generators.map(key),full:B.generators.map(key),fullImages:B.generators.map(P=>String(image(P)))};
}function checkAddition(){
 let tests=0;
 for(let T=-16n;T<=16n;T++)for(let U=-16n;U<=16n;U++)for(const e of [-1n,1n]){
  const S=U+2n*T,P=T*T-1n,w=2n*T*U+1n,V=4n*T*(T*U+1n),C=U+V+2n*e*w;
  const Y=(T*U+1n)*(U+e*w),Z=(T*V-w)*(V+e*w),D=V-U,N=(S+C)**2n-4n*(P+S*C);
  if(4n*(Z+Y)**2n!==D**2n*(4n*P*C*(U+V)+(S+C)**2n))throw Error("chord abscissa");
  if(8n*P*C*((Y+e)*D+(Z+Y)*U)+(e*(S+C)*D-2n*(Z+Y))*N!==0n)throw Error("chord ordinate");
  tests++;
 }return tests
}function periodic(cap,rows){
  const pp=[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163];
  const table=pp.map(p=>{
    const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;
    return Array.from({length:p},(_,a)=>{
      const d=new Int32Array(p),z=new Int32Array(p);let v=1;
      for(let b=0;b<p;b++)for(let j=0;j<32;j++){
        v+=a;if(v>=p)v-=p;
        if(v===0)z[b]|=1<<j;else if(!qr[v])d[b]|=1<<j;
      }return [d,z];
    });
  });
  const result=[];let survivors=0;
  for(const row of rows){
    const [a,b,c]=row.abc.map(BigInt),known=new Set(row.marks.map(String));
    const masks=pp.map((p,i)=>{
      const t=table[i],A=t[Number(a%BigInt(p))],B=t[Number(b%BigInt(p))],C=t[Number(c%BigInt(p))];
      const arr=new Int32Array(p);for(let w=0;w<p;w++)arr[w]=~(A[0][w]^B[0][w]^C[0][w])|A[1][w]|B[1][w]|C[1][w];
      return arr;
    });
    const found=[];for(let block=0;block<Math.ceil(cap/32);block++){
      let mask=-1;for(let i=0;mask&&i<pp.length;i++)mask&=masks[i][block%pp[i]];
      while(mask){const bit=mask&-mask;mask^=bit;const xnum=1+block*32+31-Math.clz32(bit);if(xnum>cap)continue;
        const x=BigInt(xnum);survivors++;
        if(square((1n+a*x)*(1n+b*x)*(1n+c*x)))found.push(String(x));
      }
    }
    for(const m of known)if(BigInt(m)<=BigInt(cap)&&!found.includes(m))throw Error("positive control missing");
    result.push({abc:row.abc,known:[...known],within:found,extra:found.filter(x=>!known.has(x))});
  }
  return {cap,curves:rows.length,positions:cap*rows.length,survivors,result};
}
const all=delta3(120);
const run=periodic(2**21,all.rows);
const directBox={cap:run.cap,curves:run.curves,positions:run.positions,survivors:run.survivors,extra:run.result.filter(x=>x.extra.length)};
const result={orbits:all.streams,positiveParameters:all.rows.length,allParametersHash:createHash('sha256').update(JSON.stringify(all.rows)).digest('hex'),knownExtras:all.rows.filter(r=>r.marks.length>3),directBox,sourceSubgroups:sourceRank(),grid:checkAddition()};
console.log(JSON.stringify(result,null,2));
