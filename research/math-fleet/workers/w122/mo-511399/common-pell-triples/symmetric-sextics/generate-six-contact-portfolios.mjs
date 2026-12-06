import {readFileSync,readdirSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import path from 'node:path';
const here=path.dirname(fileURLToPath(import.meta.url));
function locate(dir,filename){for(const e of readdirSync(dir,{withFileTypes:true})){const p=path.join(dir,e.name);if(e.isFile()&&e.name===filename)return p;if(e.isDirectory()){const f=locate(p,filename);if(f)return f;}}}
const problem=path.resolve(here,'../..');
const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}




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
}function contacts(K,D,margin){const found=new Map;let shapes=0,withPoint=0,nonzero=0,models=0,smooth=0;const masks=[64,63,65].map(m=>{const d=new Uint8Array(m);for(let k=0;k<m;k++)d[k*k%m]=1;return[m,d];});
 function ng(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a);}
 function shape(xi){const m=xi.at(-1);if(xi.reduce(ng,0)!==1)return;const flip=xi.map((x,i)=>m-xi[5-i]);const first=xi.findIndex((x,i)=>x!==flip[i]);if(first>=0&&xi[first]>flip[first])return;shapes++;
 const pts=[];for(let d=1;d<=D;d++)for(let n=-margin;n<=m*d+margin;n++){if(ng(n,d)!==1||d===1&&xi.includes(n))continue;const factors=xi.map(x=>n-d*x);if(factors.filter(x=>x<0).length%2||masks.some(([m,v])=>!v[factors.reduce((p,a)=>p*((a%m+m)%m)%m,1)]))continue;
 const W=factors.reduce((p,v)=>p*BigInt(v),1n),w=root(W);if(w*w===W)pts.push([n,d,w]);}
 if(!pts.length)return;withPoint++;nonzero+=pts.length;const tests=[...xi.map(v=>[v,1,0n]),...pts];
 for(const[n,d,w0]of pts){const D=BigInt(d),marks=xi.map(x=>D*BigInt(x)-BigInt(n));let W=[1n];for(const m of marks){const g=Array(W.length+1).fill(0n);for(let i=0;i<W.length;i++){g[i+1]+=W[i];g[i]-=m*W[i];}W=g;}if(W[0]!==w0*w0)throw Error('Taylor constant');
 for(const w of [w0,-w0]){const d1=R(W[1],2n*w),used=new Set;for(const[v,h,wy]of tests){const t=R(D*BigInt(v)-BigInt(n*h),BigInt(h));for(const sign of new Set([wy,-wy])){
 const y=R(D**3n*sign,BigInt(h)**3n);const s=t[0]?div(sub(sub(sub(y,R(w)),mul(d1,t)),mul(sq(t),t)),sq(t)):div(sub(R(W[2]),sq(d1)),R(2n*w));const key=s.join('/');if(used.has(key))continue;used.add(key);models++;
 const cf=[sub(mul(R(2n),s),R(W[5])),sub(add(sq(s),mul(R(2n),d1)),R(W[4])),sub(add(R(2n*w),mul(R(2n),mul(d1,s))),R(W[3])),sub(add(sq(d1),mul(R(2n*w),s)),R(W[2]))];if(!cf[0][0])continue;
 const den=lcm(d1[1],s[1]);const co=cf.map(x=>{const q=mul(x,R(den*den));if(q[1]!==1n)throw Error('denominator');return q[0];});const[L,M,N,C]=co,[a,b]=t;if(L*a**3n+M*a*a*b+N*a*b*b+C*b**3n)throw Error('root');const k=M*b+L*a,T=k*k-4n*L*(N*b*b+k*a),der=3n*L*a*a+2n*M*a*b+N*b*b;if(!T||!der)continue;smooth++;
 const verifySq=x=>x<0n?-1n:root(x)**2n===x?root(x):-1n;const sr=verifySq(T);let roots=null;if(sr>=0n)roots=[t,R(-k+sr,2n*L*b),R(-k-sr,2n*L*b)].map(z=>z.map(String));else if(verifySq(L*der)<0n)continue;
 // Equality of the coefficients in the original x-coordinate detects repeated root witnesses.
 const x0=BigInt(n),original=[L*D**3n,(M-3n*L*x0)*D*D,(3n*L*x0*x0-2n*M*x0+N)*D,-L*x0**3n+M*x0*x0-N*x0+C];
 const rem=original.reduce((a,b)=>gcd(a,b),0n),id=xi.join(',')+';'+original.map(v=>String(v/rem)).join(',');if(found.has(id))continue;
 const marked=marks.map(t=>{const y=mul(R(den),add(add(add(R(t*t),mul(s,R(t))),d1),R(w,t)));if(y[0]*y[0]!==y[1]*y[1]*(L*t**3n+M*t*t+N*t+C))throw Error('ordinate');return [String(t),y.map(String)];});
 found.set(id,{marks:xi,contact:[n,d,String(w)],offset:s.map(String),witness:t.map(String),co:co.map(String),roots,marked});
 }}}}}
 function visit(v){if(v.length===6){shape(v);return;}for(let i=v.at(-1)+1;i<=K-(5-v.length);i++)visit([...v,i]);}visit([0]);return {K,D,margin,shapes,withPoint,nonzero,models,smooth,candidates:[...found.values()]};}function projectContact(row,rad,build,cliques){
 const model=row.marks,[L,M,N,C]=row.co.map(BigInt),r=R(...row.witness.map(BigInt)),rootsDirect=row.roots;
 const A=add(R(M),mul(R(3n*L),r)),B=mul(R(L),add(add(mul(R(3n*L),sq(r)),mul(R(2n*M),r)),R(N)));
 const coords=row.marked.map(([x,y])=>[mul(R(L),sub(R(BigInt(x)),r)),mul(R(L),R(...y.map(BigInt)))]);
 let roots,points;
 if(rootsDirect){roots=rootsDirect.map(([p,q])=>mul(R(L),sub(R(BigInt(p),BigInt(q)),r)));points=coords;}
 else{const br=R(root(B[0]),root(B[1]));if(cmp(sq(br),B))throw Error('isogeny square');roots=[R(0n),add(A,mul(R(2n),br)),sub(A,mul(R(2n),br))];points=coords.filter(p=>p[0][0]).map(([X,Y])=>[add(add(X,A),div(B,X)),mul(Y,sub(R(1n),div(B,sq(X))))]);}
 roots.sort(cmp);const offset=roots[0],scale=roots.reduce((d,e)=>lcm(d,e[1]),1n);
 const es=roots.map(e=>mul(sub(e,offset),R(scale*scale))[0]);let common=gcd(es[1],es[2]),fac=1n;
 for(let j=2n;j<=10000n&&j*j<=common;j++)while(common%(j*j)===0n){common/=j*j;fac*=j;}
 const scale2=R(scale*scale,fac*fac),scale3=R(scale**3n,fac**3n);const rootOut=roots.map(e=>{const [x,y]=mul(sub(e,offset),scale2);if(y!==1n)throw Error('model scaling');return x;});
 const fmt=q=>q[1]===1n?String(q[0]):q.join('/');const start=points.map(([X,Y])=>[fmt(mul(sub(X,offset),scale2)),fmt(mul(Y,scale3))]);const pool=build(rootOut,start,rad);const cset=cliques(pool,6);
 return {input:model,neighbor:!rootsDirect,roots:rootOut.map(String),generators:start,radius:rad,words:pool.words,abscissas:pool.values.length,compatible:cset.counts,actual:actualCharts(pool)};
}function doubleRational(K,dlo,dhi,margin){
 function gcd(x,y){while(y)[x,y]=[y,x%y];return x<0?-x:x;}
 function bg(x,y){while(y)[x,y]=[y,x%y];return x<0n?-x:x;}
 function R(x,y){if(y<0n){x=-x;y=-y;}const d=bg(x,y);return[x/d,y/d];}
 function sqrt(x){if(x<0n)return -1n;if(!x)return 0n;let y=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){const k=(y+x/y)>>1n;if(k>=y)return y*y===x?y:-1n;y=k;}}

const patterns=[];let rationalPoints=0,fibers=0,profiles=0,cases=0,hashMatches=0,exact=0;
 function evaluate(xi,n0,d0,y0){const M=xi[5];if(xi.reduce(gcd,0)!==1)return;const rev=xi.map((v,i)=>M-xi[5-i]);let j=0;while(j<6&&xi[j]===rev[j])j++;if(j<6&&xi[j]>rev[j])return;const sum=xi.reduce((a,b)=>a+b,0),zs=xi.map(a=>6*a-sum);let poly=[1n];for(const z of zs){const next=Array(poly.length+1).fill(0n);for(let i=0;i<poly.length;i++){next[i+1]+=poly[i];next[i]-=BigInt(z)*poly[i];}poly=next;}
 const[w0,w1,w2,w3,w4]=poly;const A=4n*w2-w4*w4,B=4n*w1-2n*w4*w3,C=4n*w0-w3*w3;if(!A)return;
 const seen=new Set;
 function point(n,d,Y){rationalPoints++;const m=BigInt(n),D=BigInt(d),x=6n*m-BigInt(sum)*D,p=2n*x**3n+w4*x*D*D+w3*D**3n;
 for(const y of new Set([Y,-Y])){const k=p-432n*y;if(!k)continue;const[t,h]=R(4n*k*x+A*D**4n,4n*k*D),key=t+'/'+h;if(seen.has(key))continue;seen.add(key);
 const L=16n*(A*t-B*h)*h,N=-16n*A*t*t+32n*B*t*h+(-16n*C+8n*A*w4)*h*h,S=-16n*B*t*t+(32n*C-8n*A*w4)*t*h+8n*A*w3*h*h,F=A*A*h*h-16n*C*t*t-8n*A*w3*t*h;if(!L)continue;
 if(L*x**3n+N*x*x*D+S*x*D*D+F*D**3n)throw Error('reconstruction');const tmp=N*D+L*x,disc=tmp*tmp-4n*L*(S*D*D+tmp*x),der=3n*L*x*x+2n*N*x*D+S*D*D;if(!disc||!der)continue;fibers++;const sq=sqrt(disc);let roots=null;if(sq>=0n)roots=[R(x,D),R(-tmp+sq,2n*L*D),R(-tmp-sq,2n*L*D)].map(f=>f.map(String));else if(sqrt(L*der)<0n)continue;
 patterns.push({marks:xi.slice(),center:sum,coeff:[w4,w3,A,B,C].map(String),tau:[t,h].map(String),witness:[n,d],roots});
 }}

 point(n0,d0,y0);
}

const cap=K*dhi+margin, masks=new Int32Array(cap+1);function token(a){let x=(a+1)|0;x=Math.imul(x^(x>>>16),0x21f0aaad);x=Math.imul(x^(x>>>15),0x735a2d97);return x^(x>>>15);}
for(let p=2;p<=cap;p++){let prime=true;for(let j=2;j*j<=p;j++)if(p%j===0){prime=false;break;}if(!prime)continue;const h=token(p);for(let i=p;i<=cap;i+=p){let n=i;while(n%p===0){n/=p;masks[i]^=h;}}}
for(let d=dlo;d<=dhi;d++)for(let n=-margin;n<=K*d+margin;n++){if(!n||gcd(n,d)!==1)continue;profiles++;const terms=Array.from({length:K+1},(_,i)=>n-d*i), sig=terms.map(x=>masks[Math.abs(x)]^(x<0?token(0):0)),map=new Map;
 for(let k=3;k<=K-2;k++){const j=k-1;if(terms[j])for(let i=1;i<j;i++)if(terms[i]){const h=sig[i]^sig[j];let a=map.get(h);if(!a)map.set(h,a=[]);a.push(i*(K+1)+j);}
 if(!terms[k])continue;for(let x=k+1;x<K;x++)if(terms[x])for(let y=x+1;y<=K;y++)if(terms[y]){cases++;const a=map.get(sig[0]^sig[k]^sig[x]^sig[y]);if(!a)continue;for(const id of a){hashMatches++;const i=Math.floor(id/(K+1)),j=id%(K+1),xi=[0,i,j,k,x,y],W=xi.reduce((w,t)=>w*BigInt(terms[t]),1n),w=sqrt(W);if(w<0n)continue;exact++;evaluate(xi,n,d,w);}}}}
const distinct=new Map;for(const r of patterns)distinct.set(r.marks.join(',')+';'+r.tau.join('/'),r);return {K,dlo,dhi,margin,profiles,cases,hashMatches,exact,rationalPoints,fibers,patterns:[...distinct.values()]};}function shortRational(K,dlo,dhi,margin){
 function gcd(x,y){while(y)[x,y]=[y,x%y];return x<0?-x:x;}
 function bg(x,y){while(y)[x,y]=[y,x%y];return x<0n?-x:x;}
 function R(x,y){if(y<0n){x=-x;y=-y;}const d=bg(x,y);return[x/d,y/d];}
 function sqrt(x){if(x<0n)return -1n;if(!x)return 0n;let y=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){const k=(y+x/y)>>1n;if(k>=y)return y*y===x?y:-1n;y=k;}}

const patterns=[];let rationalPoints=0,fibers=0,profiles=0,cases=0,hashMatches=0,exact=0;
 function evaluate(xi,n0,d0,y0){const M=xi[5];if(xi.reduce(gcd,0)!==1)return;const rev=xi.map((v,i)=>M-xi[5-i]);let j=0;while(j<6&&xi[j]===rev[j])j++;if(j<6&&xi[j]>rev[j])return;const sum=xi.reduce((a,b)=>a+b,0),zs=xi.map(a=>6*a-sum);let poly=[1n];for(const z of zs){const next=Array(poly.length+1).fill(0n);for(let i=0;i<poly.length;i++){next[i+1]+=poly[i];next[i]-=BigInt(z)*poly[i];}poly=next;}
 const[w0,w1,w2,w3,w4]=poly;const A=4n*w2-w4*w4,B=4n*w1-2n*w4*w3,C=4n*w0-w3*w3;
 const seen=new Set;
 function point(n,d,Y){rationalPoints++;const D=BigInt(d),x=6n*BigInt(n)-BigInt(sum)*D,p=2n*x**3n+w4*x*D*D+w3*D**3n;
 for(const y of new Set([Y,-Y])){const[t,h]=R(-p+432n*y,D**3n),key=t+'/'+h;if(!t||seen.has(key))continue;seen.add(key);
 const L=4n*t*h,N=-A*h*h,S=2n*t*h*w4-B*h*h,F=t*t+2n*t*h*w3-C*h*h;
 if(L*x**3n+N*x*x*D+S*x*D*D+F*D**3n)throw Error('cubic root');const tmp=N*D+L*x,e=tmp*tmp-4n*L*(S*D*D+tmp*x),der=3n*L*x*x+2n*N*x*D+S*D*D;if(!e||!der)continue;fibers++;const sr=sqrt(e);let roots=null;if(sr>=0n)roots=[R(x,D),R(-tmp+sr,2n*L*D),R(-tmp-sr,2n*L*D)].map(q=>q.map(String));else if(sqrt(L*der)<0n)continue;
 patterns.push({marks:xi.slice(),center:sum,coeff:[w4,w3,A,B,C].map(String),tau:[t,h].map(String),witness:[n,d],roots});
 }}
 point(n0,d0,y0);
}

const cap=K*dhi+margin, masks=new Int32Array(cap+1);function token(a){let x=(a+1)|0;x=Math.imul(x^(x>>>16),0x21f0aaad);x=Math.imul(x^(x>>>15),0x735a2d97);return x^(x>>>15);}
for(let p=2;p<=cap;p++){let prime=true;for(let j=2;j*j<=p;j++)if(p%j===0){prime=false;break;}if(!prime)continue;const h=token(p);for(let i=p;i<=cap;i+=p){let n=i;while(n%p===0){n/=p;masks[i]^=h;}}}
for(let d=dlo;d<=dhi;d++)for(let n=-margin;n<=K*d+margin;n++){if(!n||gcd(n,d)!==1)continue;profiles++;const terms=Array.from({length:K+1},(_,i)=>n-d*i), sig=terms.map(x=>masks[Math.abs(x)]^(x<0?token(0):0)),map=new Map;
 for(let k=3;k<=K-2;k++){const j=k-1;if(terms[j])for(let i=1;i<j;i++)if(terms[i]){const h=sig[i]^sig[j];let a=map.get(h);if(!a)map.set(h,a=[]);a.push(i*(K+1)+j);}
 if(!terms[k])continue;for(let x=k+1;x<K;x++)if(terms[x])for(let y=x+1;y<=K;y++)if(terms[y]){cases++;const a=map.get(sig[0]^sig[k]^sig[x]^sig[y]);if(!a)continue;for(const id of a){hashMatches++;const i=Math.floor(id/(K+1)),j=id%(K+1),xi=[0,i,j,k,x,y],W=xi.reduce((w,t)=>w*BigInt(terms[t]),1n),w=sqrt(W);if(w<0n)continue;exact++;evaluate(xi,n,d,w);}}}}
const distinct=new Map;for(const r of patterns)distinct.set(r.marks.join(',')+';'+r.tau.join('/'),r);return {K,dlo,dhi,margin,profiles,cases,hashMatches,exact,rationalPoints,fibers,patterns:[...distinct.values()]};}function doubleProject(row,rad,build,cliques){
 const model=row.marks, sum=BigInt(row.center),[w4,w3,aa,bb,cc]=row.coeff.map(BigInt),[num,den]=row.tau.map(BigInt),[n,d]=row.witness.map(BigInt),t=R(num,den),r=R(6n*n-sum*d,d);
 const L=16n*(aa*num-bb*den)*den,M=-16n*aa*num*num+32n*bb*num*den+(-16n*cc+8n*aa*w4)*den*den,C=-16n*bb*num*num+(32n*cc-8n*aa*w4)*num*den+8n*aa*w3*den*den;
 const A=add(R(M),mul(R(3n*L),r)),B=mul(R(L),add(add(mul(R(3n*L),sq(r)),mul(R(2n*M),r)),R(C)));
 const signed=[...model.map(v=>R(6n*BigInt(v)-sum)),t],rootsDirect=row.roots;
 const coords=signed.map(z=>{const pp=add(add(mul(R(2n),mul(sq(z),z)),mul(R(w4),z)),R(w3));const y=add(mul(R(4n*den),mul(sub(z,t),pp)),R(aa*den));return [mul(R(L),sub(z,r)),mul(R(L),y)];});
 let roots,points;
 if(rootsDirect){roots=rootsDirect.map(([p,q])=>mul(R(L),sub(R(BigInt(p),BigInt(q)),r)));points=coords;}
 else{const br=R(root(B[0]),root(B[1]));if(cmp(sq(br),B))throw Error('isogeny square');roots=[R(0n),add(A,mul(R(2n),br)),sub(A,mul(R(2n),br))];points=coords.filter(p=>p[0][0]).map(([X,Y])=>[add(add(X,A),div(B,X)),mul(Y,sub(R(1n),div(B,sq(X))))]);}
 roots.sort(cmp);const offset=roots[0],scale=roots.reduce((d,e)=>lcm(d,e[1]),1n);
 const es=roots.map(e=>mul(sub(e,offset),R(scale*scale))[0]);let common=gcd(es[1],es[2]),fac=1n;
 for(let j=2n;j<=10000n&&j*j<=common;j++)while(common%(j*j)===0n){common/=j*j;fac*=j;}
 const scale2=R(scale*scale,fac*fac),scale3=R(scale**3n,fac**3n);const rootOut=roots.map(e=>{const [x,y]=mul(sub(e,offset),scale2);if(y!==1n)throw Error('model scaling');return x;});
 const fmt=q=>q[1]===1n?String(q[0]):q.join('/');const start=points.map(([X,Y])=>[fmt(mul(sub(X,offset),scale2)),fmt(mul(Y,scale3))]);const pool=build(rootOut,start,rad);const cset=cliques(pool,6);
 return {input:model,neighbor:!rootsDirect,roots:rootOut.map(String),generators:start,radius:rad,words:pool.words,abscissas:pool.values.length,compatible:cset.counts};
}function shortProjector(row,rad,build,cliques){
 const model=row.marks, sum=BigInt(row.center),[w4,w3,aa,bb,cc]=row.coeff.map(BigInt),[num,den]=row.tau.map(BigInt),[n,d]=row.witness.map(BigInt),t=R(num,den),r=R(6n*n-sum*d,d);
 const L=4n*num*den,M=-aa*den*den,C=2n*num*den*w4-bb*den*den;
 const A=add(R(M),mul(R(3n*L),r)),B=mul(R(L),add(add(mul(R(3n*L),sq(r)),mul(R(2n*M),r)),R(C)));
 const rootsDirect=row.roots;const coords=model.map(v=>{const z=R(6n*BigInt(v)-sum),U=add(add(mul(R(2n),mul(sq(z),z)),mul(R(w4),z)),R(w3));return [mul(R(L),sub(z,r)),mul(R(L),add(mul(R(den),U),R(num)))];});
 let roots,points;
 if(rootsDirect){roots=rootsDirect.map(([p,q])=>mul(R(L),sub(R(BigInt(p),BigInt(q)),r)));points=coords;}
 else{const br=R(root(B[0]),root(B[1]));if(cmp(sq(br),B))throw Error('isogeny square');roots=[R(0n),add(A,mul(R(2n),br)),sub(A,mul(R(2n),br))];points=coords.filter(p=>p[0][0]).map(([X,Y])=>[add(add(X,A),div(B,X)),mul(Y,sub(R(1n),div(B,sq(X))))]);}
 roots.sort(cmp);const offset=roots[0],scale=roots.reduce((d,e)=>lcm(d,e[1]),1n);
 const es=roots.map(e=>mul(sub(e,offset),R(scale*scale))[0]);let common=gcd(es[1],es[2]),fac=1n;
 for(let j=2n;j<=10000n&&j*j<=common;j++)while(common%(j*j)===0n){common/=j*j;fac*=j;}
 const scale2=R(scale*scale,fac*fac),scale3=R(scale**3n,fac**3n);const rootOut=roots.map(e=>{const [x,y]=mul(sub(e,offset),scale2);if(y!==1n)throw Error('model scaling');return x;});
 const fmt=q=>q[1]===1n?String(q[0]):q.join('/');const start=points.map(([X,Y])=>[fmt(mul(sub(X,offset),scale2)),fmt(mul(Y,scale3))]);const pool=build(rootOut,start,rad);const cset=cliques(pool,6);
 return {input:model,neighbor:!rootsDirect,roots:rootOut.map(String),generators:start,radius:rad,words:pool.words,abscissas:pool.values.length,compatible:cset.counts};
}function arbitrarySextics(K,extraDen,extraWidth){
 function gcd(x,y){while(y)[x,y]=[y,x%y];return x<0?-x:x;}
 function bg(x,y){while(y)[x,y]=[y,x%y];return x<0n?-x:x;}
 function R(x,y){if(y<0n){x=-x;y=-y;}const d=bg(x,y);return[x/d,y/d];}
 function sqrt(x){if(x<0n)return -1n;if(!x)return 0n;let y=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){const k=(y+x/y)>>1n;if(k>=y)return y*y===x?y:-1n;y=k;}}
 const patterns=[],qrs=[64,63,65].map(m=>{const s=new Uint8Array(m);for(let i=0;i<m;i++)s[i*i%m]=1;return [m,s];});let shapes=0,rationalPoints=0,fibers=0;
 function shape(xi){const M=xi[5];if(xi.reduce(gcd,0)!==1)return;const rev=xi.map((v,i)=>M-xi[5-i]);let j=0;while(j<6&&xi[j]===rev[j])j++;if(j<6&&xi[j]>rev[j])return;shapes++;const sum=xi.reduce((a,b)=>a+b,0),zs=xi.map(a=>6*a-sum);let poly=[1n];for(const z of zs){const next=Array(poly.length+1).fill(0n);for(let i=0;i<poly.length;i++){next[i+1]+=poly[i];next[i]-=BigInt(z)*poly[i];}poly=next;}
 const[w0,w1,w2,w3,w4]=poly;const A=4n*w2-w4*w4,B=4n*w1-2n*w4*w3,C=4n*w0-w3*w3;
 const seen=new Set;
 function point(n,d,Y){rationalPoints++;const D=BigInt(d),x=6n*BigInt(n)-BigInt(sum)*D,p=2n*x**3n+w4*x*D*D+w3*D**3n;
 for(const y of new Set([Y,-Y])){const[t,h]=R(-p+432n*y,D**3n),key=t+'/'+h;if(!t||seen.has(key))continue;seen.add(key);
 const L=4n*t*h,N=-A*h*h,S=2n*t*h*w4-B*h*h,F=t*t+2n*t*h*w3-C*h*h;
 if(L*x**3n+N*x*x*D+S*x*D*D+F*D**3n)throw Error('cubic root');const tmp=N*D+L*x,e=tmp*tmp-4n*L*(S*D*D+tmp*x),der=3n*L*x*x+2n*N*x*D+S*D*D;if(!e||!der)continue;fibers++;const sr=sqrt(e);let roots=null;if(sr>=0n)roots=[R(x,D),R(-tmp+sr,2n*L*D),R(-tmp-sr,2n*L*D)].map(q=>q.map(String));else if(sqrt(L*der)<0n)continue;
 patterns.push({marks:xi.slice(),center:sum,coeff:[w4,w3,A,B,C].map(String),tau:[t,h].map(String),witness:[n,d],roots});
 }}
 for(const n of xi)point(n,1,0n);if(!extraDen)return;
 for(let d=1;d<=extraDen;d++)for(let n=-extraWidth;n<=M*d+extraWidth;n++){if(gcd(n,d)!==1||d===1&&xi.includes(n))continue;const v=xi.map(z=>n-d*z);if(v.filter(a=>a<0).length%2)continue;if(!qrs.every(([m,s])=>s[v.reduce((u,t)=>u*((t%m+m)%m)%m,1)]))continue;const w=sqrt(v.reduce((u,t)=>u*BigInt(t),1n));if(w>=0n)point(n,d,w);}
 }
 function grow(arr){if(arr.length===6){shape(arr);return;}for(let n=arr.at(-1)+1;n<=K-(5-arr.length);n++)grow([...arr,n]);}grow([0]);return {K,extraDen,extraWidth,shapes,rationalPoints,fibers,patterns};}
function sexticPortfolio(mode){
 const seen=new Set(),found=new Map(),stats={incidences:0,unique:0,words:0,abscissas:0,tests:0,max:0};
 const red=(row,rad,project)=>{stats.incidences++;const key=JSON.stringify([row.marks,row.tau??row.co]);if(seen.has(key))return;seen.add(key);stats.unique++;
   let a;const z=project(row,rad,(roots,gen,r)=>{const p=buildRationalPointPool(roots,gen,r);a=actualCharts(p);return p;},()=>({counts:[]}));
   stats.words+=z.words;stats.abscissas+=z.abscissas;stats.tests+=a.tests;stats.max=Math.max(stats.max,a.max);
   for(const h of a.atLeastTwo){const k=h.abc.join();if(!found.has(k)||found.get(k).marks.length<h.marks.length)found.set(k,h);}
 };
 if(mode==='double')for(let d=1;d<=12;d++)for(const r of doubleRational(65,d,d,130).patterns)red(r,4,doubleProject);
 else if(mode==='branch')for(const r of arbitrarySextics(35,0,0).patterns)red(r,2,shortProjector);
 else if(mode==='short')for(let d=1;d<=12;d++)for(const r of shortRational(65,d,d,130).patterns)red(r,2,shortProjector);
 else if(mode==='contact')for(const r of contacts(18,4,12).candidates)red(r,4,projectContact);
 else throw Error('unknown mode');
 return{stats,hits:[...found.values()]};
}

function denseFixedPair(a,b,heights,bound,pool,modules){
 const {factor,root,mod,inv,powmod}=modules('complete-three-fibers.mjs'),{field}=modules('nine-unrestricted-fibers.mjs');
 const sf=n=>factor(n).reduce((k,[v,e])=>e%2?k*BigInt(v):k,1n),H=heights,ds=H.map(h=>field(sf(1+a*h),sf(1+b*h)));
 const mods=[64,63,65,11,17,19,23,29,31,37,41,43,47,53,59];const masks=H.map((h,i)=>mods.map(m=>{const d=Number(ds[i]%BigInt(m)),s=new Uint8Array(m);for(let j=0;j<m;j++)s[d*j*j%m]=1;let bits=0n;for(let j=0;j<m;j++)if(s[(1+h*j)%m])bits|=1n<<BigInt(j);return bits;}));
 const force=H.map((h,i)=>factor(Number(ds[i])).filter(([p])=>p>2).map(([pp])=>{const p=BigInt(pp);return[p,mod(-inv(BigInt(h)%p,p),p)];}));
 function compatible(i,j){return force[i].every(([p,x])=>{const r=(1n+BigInt(H[j])*x)%p;return !r||ds[j]%p!==0n&&powmod(r*ds[j]%p,(p-1n)/2n,p)===1n;});}
 const candidates=new Map;let pairs=0,local=0,occurrences=0;
 for(let j=1;j<H.length;j++)for(let i=0;i<j;i++){pairs++;if(!masks[i].every((m,k)=>(m&masks[j][k])!==0n)||!compatible(i,j)||!compatible(j,i))continue;local++;
 for(const c of pool([H[i],H[j]],[ds[i],ds[j]],bound,modules)){if(BigInt(c)<=BigInt(b))continue;occurrences++;let set=candidates.get(c);if(!set)candidates.set(c,set=new Set);set.add(i);set.add(j);}}
 const triples=[];for(const [c,inds]of candidates){if(inds.size<3)continue;const K=BigInt(c),xs=[...inds].sort((a,b)=>a-b).map(i=>{const h=H[i],f=BigInt(1+a*h)*BigInt(1+b*h)*(1n+K*BigInt(h)),y=root(f);if(y*y!==f)throw Error('positive control');return[h,String(y)];});triples.push({abc:[String(a),String(b),c],marks:xs});}
 triples.sort((u,v)=>BigInt(u.abc[2])<BigInt(v.abc[2])?-1:1);return {a,b,pairs,local,occurrences,candidates:candidates.size,triples};
}
const records=readFileSync(path.join(here,'expanded-fiber-records.jsonl'),'utf8').trim().split('\n').map(JSON.parse);
const expected=tag=>new Set(records.filter(r=>r.found.includes(tag)).map(r=>r.cover.abc.join()));
function same(result,tag){const E=expected(tag);if(E.size!==result.size||[...result].some(k=>!E.has(k)))throw Error('model set '+tag);}
const mode=process.argv[2]||'all';
if(mode==='dense'||mode==='all'){
 const names=['complete-three-fibers.mjs','nine-unrestricted-fibers.mjs','original-class-fields.mjs','balanced-pell-orbits.mjs','single-orbit-exponent-sieve.mjs','verify-mixed-pools.mjs'];
 const mods={};for(const n of names){const p=locate(problem,n);if(!p)throw Error(n);mods[n]=await import(pathToFileURL(p));}const get=n=>mods[n];
 const hs=Array.from({length:256},(_,i)=>i+1),seen=new Set;
 for(let b=2;b<=12;b++)for(let a=1;a<b;a++)for(const r of denseFixedPair(a,b,hs,10n**75n,mods['verify-mixed-pools.mjs'].classPool,get).triples)seen.add(r.abc.join());
 same(seen,'dense-pair');console.log('dense',seen.size);
}
const sp=new Set;
for(const k of ['double','branch','short','contact'])if(mode==='all'||mode===k){
 const result=sexticPortfolio(k),s=new Set(result.hits.map(x=>x.abc.join()));
 if(k==='double')same(s,'double-root');else for(const value of s)sp.add(value);
 console.log(k,JSON.stringify(result.stats),s.size);
}
if(mode==='all')same(sp,'ordinate-and-contact');
