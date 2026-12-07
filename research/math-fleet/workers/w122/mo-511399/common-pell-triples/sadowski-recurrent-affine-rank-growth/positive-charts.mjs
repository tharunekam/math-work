// The exact Jacobian and fraction routines are shared in substance with ../origin-catalog/origin-catalog.mjs.
// Exact global-origin solver on split rank-one and rank-two rational elliptic curves.
// The original allgens input supplies a certified free basis and the torsion generators.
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


function parameterLaw() {
 const A=-126n,B=4257n;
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


function searchFibers(vBound, xBound, moduli, minDen=1, maxDen=xBound, minVden=1, maxVden=vBound) {
  function gcd(a,b){a=Math.abs(a);while(b){const n=a%b;a=b;b=n;}return a;}
  function mod(n,p){return (n%p+p)%p;}
  function sqrt(n){if(n<0n)return -1n;if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let b=(a+n/a)>>1n;if(b>=a)return a;a=b;}}
  const xs=[];
  for(let j=minDen;j<=maxDen;j++)for(let i=-xBound;i<=xBound;i++)if(i!==0&&i!==-j&&gcd(i,j)===1)xs.push([i,j]);
  const blocks=Math.ceil(xs.length/32);
  const tables=moduli.map(p=>{
    const sq=new Set(Array.from({length:p},(_,a)=>a*a%p)), inv=new Int16Array(p);
    for(let u=1;u<p;u++)for(let s=1;s<p;s++)if(u*s%p===1)inv[u]=s;
    const orbit=xs.map(([n,d])=>d%p===0?p:mod(n*inv[d%p],p));
    const classes=[];
    for(let a=0;a<=p;a++) {
      const z=a===p?1:a,q=a===p?0:1, D=mod(8*q*q+10*z*q-z*z,p),G=mod(5*z*z-2*z*q-40*q*q,p),F=mod(z**4+76*z*z*q*q+64*q**4,p);
      const allowed=new Uint8Array(p+1);
      for(let h=0;h<=p;h++){
        const n=h===p?1:h,d=h===p?0:1;
        const k=mod((n+d)*d*D,p)*mod(D*d+G*n,p)%p*mod(D*D*d+F*n,p)%p;
        allowed[h]=sq.has(k)?1:0;
      }
      const mask=new Uint32Array(blocks);
      for(let b=0;b<blocks;b++) {
        let word=0;const last=Math.min(32,xs.length-32*b);
        for(let j=0;j<last;j++)word|=allowed[orbit[32*b+j]]<<j;
        mask[b]=word;
      }
      classes.push(mask);
    }
    return {p,inv,classes};
  });
  let parameters=0,survivors=0,squares=0;
  const hits=[];
  for(let q=minVden;q<=maxVden;q++)for(let z=-vBound;z<=vBound;z++) {
    if(gcd(z,q)!==1)continue;
    const D=8*q*q+10*z*q-z*z,G=5*z*z-2*z*q-40*q*q;
    if(D*G<=0 || z*(z-4*q)*(z+2*q)*(z-6*q)*(3*z+4*q)===0)continue;
    const Z=BigInt(z),Q=BigInt(q), DD=BigInt(D),GG=BigInt(G),FF=Z**4n+76n*Z*Z*Q*Q+64n*Q**4n;
    parameters++;
    const masks=tables.map(({p,inv,classes})=>classes[q%p===0?p:mod(z*inv[q%p],p)]);
    const findings=[];
    for(let b=0;b<blocks;b++){
      let bits=masks[0][b];
      for(let m=1;m<masks.length&&bits;m++)bits &= masks[m][b];
      while(bits){const l=31-Math.clz32(bits&-bits);bits&=bits-1;
        const [i,d]=xs[(b<<5)+l],n=BigInt(i),e=BigInt(d),val=(e+n)*e*DD*(DD*e+GG*n)*(DD*DD*e+FF*n);
        if(val<=0n)continue;survivors++;
        let s=sqrt(val);if(s*s!==val)continue;
        squares++;findings.push([i,d,String(s)]);
      }
    }
    if(findings.length)hits.push({z,q,findings});
  }
  return {vBound,xBound,moduli,parameters,abscissae:xs.length,survivors,squares,hits};
}

function independentFibers(search) {
  const primes=[];
  for(let p=3;p<300;p+=2){let prime=true;for(let i=2;i*i<=p;i++)if(p%i===0)prime=false;if(prime)primes.push([BigInt(p),new Set(Array.from({length:p},(_,i)=>i*i%p))]);}
  function squareCode(a){
    if(!a)throw Error('zero coordinate');
    let code=a<0n?1n:0n, t=a, bit=0n;
    while(t%2n===0n){t/=2n;bit^=1n;}
    const unit=Number((t%8n+8n)%8n); code=(code<<3n)|(bit<<2n)|BigInt([0,0,0,3,0,2,0,1][unit]);
    for(const [p,squares] of primes) {
      let q=a,e=0n;while(q%p===0n){q/=p;e^=1n;}
      code=(code<<2n)|(e<<1n)|(squares.has(Number((q%p+p)%p))?0n:1n);
    }
    return code;
  }
  function pair(a,b){return (squareCode(a)<<160n)|squareCode(b);}
  function insert(rows,x){
    while(x){const i=x.toString(2).length-1;if(!rows[i]){rows[i]=x;return true;}x^=rows[i];}
    return false;
  }
  const distinct=new Set(),results=[];
  for(const v of search.hits) {
    const z=BigInt(v.z),q=BigInt(v.q), D=8n*q*q+10n*z*q-z*z,G=5n*z*z-2n*z*q-40n*q*q,F=z**4n+76n*z*z*q*q+64n*q**4n;
    const tkey=rat(z*z-6n*z*q-8n*q*q,D).join('/');
    if(distinct.has(tkey))continue;distinct.add(tkey);
    const P=6n*D*(z-4n*q)*(z+2n*q)*F,Q=4n*D*z*q*G*G;
    const values=[0n,P,Q].sort((a,b)=>a<b?-1:1), low=values[0], roots=values.map(x=>x-low);
    const rows=[],gen=[],extra=[];
    insert(rows,pair(P*Q,-P));insert(rows,pair(P,P*(P-Q)));
    for(const a of [0n,z*z+2n*z*q-56n*q*q,3n*z*z-14n*z*q-24n*q*q]) {
      const X=F*G*(D+a),H=X*(X-P)*(X-Q),Y=isqrt(H);
      if(Y*Y!==H)throw Error('generic specialized model');
      if(Y===0n)continue;
      insert(rows,pair(X,X-P));gen.push([X-low,Y,1n].map(String));
    }
    const old=rows.filter(Boolean).length;
    for(const [i,j,s] of v.findings) {
      const n=BigInt(i),d=BigInt(j),X=D*F*G*(d+n);
      const [A,B]=rat(X,d), h=isqrt(B);
      if(h*h!==B)throw Error('unexpected abscissa denominator');
      const shifted=A-low*B, ysqr=roots.reduce((r,e)=>r*(shifted-e*B),1n),Y=isqrt(ysqr);
      if(Y*Y!==ysqr)throw Error('new point check');
      const independent=insert(rows,pair(X*d,(X-P*d)*d));
      if(independent)extra.push({source:[i,j],point:[shifted,Y,h].map(String)});
    }
    if(extra.length)results.push({v:[v.z,v.q],parameter:tkey,original:old,rankLower:rows.filter(Boolean).length-2,roots:roots.map(String),gen,extra});
  }
  return {parameterCount:distinct.size,curves:results};
}

function chartPool(row,radius,cap) {
 const roots=row.roots.map(BigInt),g=gcd(roots[1],roots[2]),p=roots[1]/g,q=roots[2]/g;
 const op=jacobian(roots),arr=[...row.gen,...row.extra.map(r=>r.point)].map(r=>r.map(BigInt));
 const sets=arr.map(P=>{const steps=[null];for(let k=1;k<=radius;k++)steps.push(op.add(steps[k-1],P));return steps;});
 const found=new Map(),seen=new Set();let words=0,calls=0,skipped=0,tests=0;
 function model(raw){
  if(!raw)return;
  const [n,d]=rat(raw[0],raw[1]*g);if(n<=2n*q*d)return;
  const key=n+'/'+d;if(seen.has(key))return;seen.add(key);
  let bound=(n-1n)/(q*d);if(bound>BigInt(cap)){bound=BigInt(cap);skipped++;}
  const first=p*d,second=q*d,hi=Number(bound);
  for(let j=2;j<=hi;j++){
   tests++;const k=BigInt(j),a=k*(n-first),b=n-k*first;if(a%b!==0n)continue;
   const m=a/b,c=k*(n-second),f=n-k*second;if(c%f!==0n)continue;
   const s=c/f,delta=k*m*s,y=isqrt(delta);if(y*y!==delta)continue;
   const x=gcd(gcd(k-1n,m-1n),s-1n),abc=[k-1n,m-1n,s-1n].map(t=>String(t/x));
   if(abc.reduce((a,t)=>a*(1n+BigInt(t)*x),1n)!==delta)throw Error('wrong positive input');
   const id=String(abc);if(!found.has(id))found.set(id,{abc,marks:new Map()});
   found.get(id).marks.set(String(x),String(y));calls++;
  }
 }
 function walk(i,current,positive){
  if(i===arr.length){
   words++;const raw=current?[current[0],current[2]**2n]:null;
   model(raw);for(let j=0;j<3;j++)model(op.shift(raw,j));return;
  }
  walk(i+1,current,positive);
  for(let k=1;k<=radius;k++){const P=sets[i][k];if(!P)continue;
   walk(i+1,op.add(current,P),true);
   if(positive)walk(i+1,op.add(current,[P[0],-P[1],P[2]]),true);
  }
 }
 walk(0,null,false);
 return {parameter:row.parameter,radius,cap,words,exterior:seen.size,truncated:skipped,tests,hits:calls,charts:[...found.values()].map(c=>({abc:c.abc,marks:[...c.marks]}))};
}

function parameterGrid(limit) {
 const E=parameterLaw(), A=[3n,108n,1n],B=[99n,396n,1n],P=[528n,10692n,1n];
 const multiples=(T)=>{let r=[null],d=E.add(T,T);for(let k=1;k<=limit;k++)r.push(E.add(r[k-1],d));return i=>i<0?[r[-i][0],-r[-i][1],r[-i][2]]:r[i];};
 const a=multiples(A),b=multiples(B),seen=new Set(),src=[];
 for(let i=-limit;i<=limit;i++)for(let j=-limit;j<=limit;j++){
  const U=E.add(E.add(P,a(i)),b(j));if(!U)continue;
  const [X,Y,Z]=U;if(Y*Y!==X*(X*X-126n*X*Z*Z+4257n*Z**4n))throw Error('parameter point off curve');
  const[num,den]=rat(X,33n*Z*Z),S=isqrt(num),T=isqrt(den);if(S*S!==num||T*T!==den||!S)throw Error('square class of X');
  const [r,d]=rat(num-4n*den,3n*den);
  if(r<=0n)continue;
  const key=r+'/'+d;if(seen.has(key))continue;seen.add(key);
  const[u,h]=rat(Y*T,99n*S*Z**3n);
  if(u*u*d*d!==h*h*(33n*r*r+46n*r*d+17n*d*d))throw Error('parameter conic');
  const [z,q]=rat((u-2n*h)*d+5n*h*(r+d),h*(r+d));
  const D=8n*q*q+10n*z*q-z*z,G=5n*z*z-2n*z*q-40n*q*q,F=z**4n+76n*z*z*q*q+64n*q**4n;
  const value=3n*4n*D*(4n*D-G)*(4n*D*D-F),s=isqrt(value);
  if(s*s!==value)throw Error('constant input failed');
  src.push({z:String(z),q:String(q),findings:[[-1,4,String(s)]],m:[i,j],t:[String(r),String(d)],u:[String(u),String(h)]});
 }
 return src;
}

function searchControl(fast=false) {
 const pr=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83];
 const first=searchFibers(280,120,pr), ranks=independentFibers(first);
 if(first.parameters!==26544||first.abscissae!==17541||first.squares!==508||ranks.curves.length!==16)throw Error('first source box');
 const stats=rows=>({curves:rows.length,words:rows.reduce((n,x)=>n+x.words,0),exterior:rows.reduce((n,x)=>n+x.exterior,0),tests:rows.reduce((n,x)=>n+x.tests,0),truncated:rows.reduce((n,x)=>n+x.truncated,0),outputs:rows.flatMap(x=>x.charts)});
 const result={firstBox:{parameters:first.parameters,marks:first.squares,rankCertificates:ranks.curves.map(x=>[x.parameter,x.rankLower])}};
 if(fast)return result;
 const extra=new Map();let marks=0,survivors=0,size=0;
 for(let d=1;d<=512;d+=32){const box=searchFibers(110,512,[...pr,89,97],d,d+31);size+=box.abscissae;marks+=box.squares;survivors+=box.survivors;
  for(const h of box.hits){const k=h.z+'/'+h.q;if(!extra.has(k))extra.set(k,{...h,findings:[]});extra.get(k).findings.push(...h.findings);}}
 if(marks!==1742||size!==319405||survivors!==17176)throw Error('second source box');
 const rich=independentFibers({hits:[...extra.values()]});
 result.secondBox={parameters:4134,marks,rankCertificates:rich.curves.map(x=>[x.parameter,x.rankLower])};
 const three=rich.curves.filter(x=>x.rankLower>=5);if(three.length!==3)throw Error('rank-five sources');
 result.firstOrigins=stats(ranks.curves.map(x=>chartPool(x,x.rankLower===5?3:2,20000)));
 result.rankFiveOrigins=stats(three.map(x=>chartPool(x,3,20000)));
 const grid=parameterGrid(4),family=independentFibers({hits:grid});
 if(grid.length!==15||family.curves.filter(x=>x.rankLower>=4).length!==14)throw Error('elliptic-base rank fibers');
 result.parameterGrid=stats(family.curves.map(x=>chartPool(x,2,10000)));
 if(result.firstOrigins.tests!==2432497||result.rankFiveOrigins.tests!==3125113||result.parameterGrid.tests!==594701)throw Error('origin replay');
 return result;
}

console.log(JSON.stringify(searchControl(process.argv.includes('--quick')),null,2));
