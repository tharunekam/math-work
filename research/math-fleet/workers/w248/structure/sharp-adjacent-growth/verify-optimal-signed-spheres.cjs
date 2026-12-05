'use strict';
const {model,plus,minus,mul,scale,eq,sign,words,h,matmul,S,Si,T,I,matrix,directShares}=require('./signed-transport-arithmetic.cjs');
const read=p=>JSON.parse(require('node:fs').readFileSync(require('node:path').join(__dirname,p),'utf8'));
function wholeShares(k,small,cert){
 const F=[0n,1n];while(F.length<=k+3)F.push(F.at(-1)+F.at(-2));
 const r=cert.small.find(row=>row&&row.k===k);
 if(r)return {n:F[k+2],m:F[k+3],units:BigInt(r.den),get:w=>[BigInt(r.shares[w]),0n]};
 const a=directShares(k,small),V=cert.contexts,den=BigInt(cert.den),unit=[den*a.units,0n],q0=[(den*a.units*(a.m-a.n))/a.n,0n];
 const base=w=>plus(scale(a.get(w),den),[a.units*BigInt(cert.matrix[V.indexOf(w.slice(0,4))][V.indexOf(w.slice(-4))]),0n]);
 const B=minus(unit,base('1'+'0'.repeat(k))),target='0'.repeat(k-2)+'101',C=minus(q0,base(target));
 const necklace=new Set(Array.from({length:k+1},(_,j)=>target.slice(j)+target.slice(0,j)));
 return {n:a.n,m:a.m,units:unit[0],get:w=>w.split('1').length===2?plus(base(w),B):necklace.has(w)?plus(base(w),C):base(w)};
}
function checkWhole(k,small,cert){
 const a=wholeShares(k,small,cert),unit=[a.units,0n],V=words(k),E=words(k+1),load=new Map(V.map(w=>[w,[0n,0n]])),z='0'.repeat(k),qt=a.get(z+'1');
 if(!eq(scale(qt,a.n),scale(unit,a.m-a.n))||!eq(a.get('1'+z),unit)||sign(minus(a.get('0'.repeat(k-1)+'10'),qt))<0||sign(minus(a.get('0'.repeat(k-2)+'101'),qt))<0)throw Error('whole special arcs '+k);
 for(const w of E){const v=a.get(w),p=w.slice(0,-1),s=w.slice(1);if(sign(v)<0||sign(minus(unit,v))<0)throw Error('whole capacity '+[k,w]);
 load.set(p,plus(load.get(p),v));load.set(s,plus(load.get(s),minus(unit,v)));}
 if(![...load.values()].every(x=>eq(scale(x,a.n),scale(unit,a.m))))throw Error('whole balance '+k);
 return E.length;
}function certifyWholeLimit(cert) {
 const D=10n**12n;
 const divLo=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),divHi=(a,b)=>-divLo(-a,b);
 const rat=(a,b=1)=>[divLo(BigInt(a)*D,BigInt(b)),divHi(BigInt(a)*D,BigInt(b))];
 const add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-b,-a],sub=(x,y)=>add(x,neg(y));
 const prod=([a,b],[c,d])=>{const t=[a*c,a*d,b*c,b*d].sort((x,y)=>x<y?-1:x>y?1:0);return [divLo(t[0],D),divHi(t[3],D)];};
 const pow=(x,n)=>{let z=rat(1);for(let i=0;i<n;i++)z=prod(z,x);return z;};
 const q=[618033988749n,618033988750n],I=rat(1),Z=rat(0),
 th=sub(I,q),ph=add(I,q),eta=neg(th),c=rat(7,20),U=prod(rat(1,5),add(I,prod(rat(2),q))),
 b=sub(sub(I,c),prod(q,U)),H=x=>x==='0'?ph:I,invH=x=>x==='0'?q:I;
 if(q[0]*q[0]+D*q[0]>=D*D||q[1]*q[1]+D*q[1]<=D*D)throw Error('q enclosure');
 const E=prod(rat(20),pow(rat(5,8),37));if(E[1]>=rat(1,100000)[0]||pow(th,17)[1]>=rat(1,100000)[0])throw Error('analytic errors');
 const V=cert.contexts,C=cert.matrix,get=(p,t)=>rat(C[V.indexOf(p)][V.indexOf(t)],cert.den),cw=w=>get(w.slice(0,4),w.slice(-4));
 let min=D,cases=0;const check=(v,label)=>{cases++;if(v[0]<=rat(1,1000)[1])throw Error('insufficient analytic margin '+label+' '+v);if(v[0]<min)min=v[0];};
 const hi=get('1000','0000');if(C[V.indexOf('1000')][V.indexOf('0000')]!==C[V.indexOf('0000')][V.indexOf('0001')])throw Error('pure circulation mismatch');
 check(sub(b,hi),'remaining shift');
 for(const p of V)for(const t of V){
  let row=0,col=0;
  for(const x of ['0','1'])if(t.at(-1)!=='1'||x!=='1')row+=C[V.indexOf(p)][V.indexOf(t.slice(1)+x)];
  for(const x of ['0','1'])if(p[0]!=='1'||x!=='1')col+=C[V.indexOf(x+p.slice(0,-1))][V.indexOf(t)];
  if(row!==col)throw Error('context circulation');
  let W=[0n,D];for(const x of t.slice(0,-1))W=sub(invH(x),prod(th,W));
  let z=prod(prod(q,H(t.at(-1))),add(prod(c,H(p[0])),prod(p[0]==='0'?neg(th):q,W)));
  z=add(z,get(p,t));check(z,'base lower');check(sub(I,z),'base upper');
 }
 for(let i=1;i<=4;i++)for(let t=0;t<=8;t++){
  if(i<4&&t<8)continue;
  const w='0'.repeat(i)+'1'+'0'.repeat(t+1),rad=pow(th,8)[1];
  const v=add(U,prod(th,t===8?[-rad,rad]:pow(eta,t)));
  const z=sub(prod(c,ph),prod(th,v)),l=add(add(z,cw(w)),sub(b,hi));
  check(sub(l,q),'single lower');check(sub(I,l),'single upper');
 }
 // Every length-13 cut window of 0^(k-2)101, k>=18, is represented in this period.
 const p='0'.repeat(37)+'101',q0=w=>{let T=[0n,D];for(const x of w.slice(-9,-1))T=sub(invH(x),prod(th,T));return add(cw(w),prod(prod(q,H(w.at(-1))),add(prod(c,H(w[0])),prod(w[0]==='0'?neg(th):q,T))));};
 const addTwo=sub(q,q0(p));
 for(let j=0;j<p.length;j++){
   const rot=p.slice(j)+p.slice(0,j),v=add(q0(rot),addTwo);
   check(v,'two-rotation lower');check(sub(I,v),'two-rotation upper');
 }
 return {cases,minMarginNumerator:min.toString(),scale:D.toString()};
}function maxFlow(n,source,sink,arcs){
 const adj=Array.from({length:n},()=>[]);for(const [i,j,c] of arcs){
   const a={to:j,cap:c,rev:adj[j].length},b={to:i,cap:0,rev:adj[i].length};adj[i].push(a);adj[j].push(b);}
 let total=0,level;
 for(;;){level=Array(n).fill(-1);level[source]=0;const q=[source];
  for(let z=0;z<q.length;z++)for(const a of adj[q[z]])if(a.cap>0&&level[a.to]<0){level[a.to]=level[q[z]]+1;q.push(a.to);}
  if(level[sink]<0)break;const ptr=Array(n).fill(0);
  function dfs(v,f){if(v===sink)return f;
   for(;ptr[v]<adj[v].length;ptr[v]++){const a=adj[v][ptr[v]];if(a.cap>0&&level[a.to]===level[v]+1){
    const z=dfs(a.to,Math.min(f,a.cap));if(z){a.cap-=z;adj[a.to][a.rev].cap+=z;return z;}}}return 0;}
  let z;while((z=dfs(source,Number.MAX_SAFE_INTEGER)))total+=z;
 }
 return {total,cut:level.map(v=>v>=0)};
}
function fourth(n=0){
 const mod=x=>n?(x%n+n)%n:x, norm=x=>x.map(mod),key=x=>norm(x).join(','),seen=new Set([key(I)]),levels=[[I]],moves=[S,Si,T(1),T(-1)];
 for(let d=1;d<=4;d++){const q=[];for(const x of levels[d-1])for(const j of moves){const y=norm(matmul(x,j)),z=key(y);if(!seen.has(z)){seen.add(z);q.push(y);}}levels.push(q);}
 const X=levels[4],Y=levels[3],src=X.length+Y.length,sink=src+1,arcs=[],idx=new Map(Y.map((y,i)=>[key(y),i]));
 for(let i=0;i<X.length;i++){const x=X[i],nn=new Set();for(const j of moves)for(const v of [matmul(j,x),matmul(x,j),matmul(matmul(matmul(S,j),Si),x)])if(idx.has(key(v)))nn.add(idx.get(key(v)));
 arcs.push([src,i,5]);for(const q of nn)arcs.push([i,X.length+q,5*X.length+1]);}
 for(let j=0;j<Y.length;j++)arcs.push([X.length+j,sink,8]);const v=maxFlow(sink+1,src,sink,arcs);
 if(v.total!==5*X.length)throw Error('radius four mismatch '+n);return [n,X.length,Y.length,v.total];
}function signedWord(w,sigma){let x=I,first=true,letters=[];for(const a of w){
 let j=a==='p'?T(1):a==='m'?T(-1):first&&sigma===-1?Si:S;
 if(a==='s')first=false;letters.push(j);x=matmul(x,j);
 }return [x,letters];}
const inv=([a,b,c,d])=>[d,-b,-c,a];
function wholeActual(n,small,cert){
 const g=model(n,'p',true),p=model(n,'p'),mod=x=>(x%n+n)%n,sk=x=>g.key(x.map(mod)),dist=x=>g.seen.get(sk(x)).length;
 let A=-1,B=-1,m=Math.floor(n/2);
 for(let j=0;j<=m;j++){const x=dist(T(j)),y=dist(T(j).map(a=>-a));if(y>x)B=j;if(y===x+2)A=j;}
 const levels=[];for(const {m:x,w} of g.queue)(levels[w.length]||=new Set()).add(sk(x));
 const out=[];
 for(let d=5;d<levels.length;d++){
  const early=d<=A+1||(A===B&&d===A+2),late=d>=Math.max(A+3,B+2);
  const middle=!early&&!late;
  const k=d-1,z='0'.repeat(k),wgt=early?wholeShares(k,small,cert):directShares(k,small),unit=[wgt.units,0n];
  const extra=early?wgt.get(z+'1'):[0n,0n],ch=new Map(),pr=new Map(),M=[S,Si,T(1),T(-1)];
  function put(x,y,v){
   if(sign(v)<0)throw Error('negative mass');if(!sign(v))return;
   const ix=sk(x),iy=sk(y);
   if(!levels[d].has(ix)||!levels[d-1].has(iy))throw Error('nonphysical '+[n,d,x,y]);
   if(!M.some(j=>sk(matmul(j,y))===ix||sk(matmul(y,j))===ix||sk(matmul(matmul(matmul(S,j),Si),y))===ix))throw Error('illegal relation '+[n,d]);
   ch.set(ix,plus(ch.get(ix)||[0n,0n],v));pr.set(iy,plus(pr.get(iy)||[0n,0n],v));
  }
  if(early)for(const e of [1,-1]){
   if(d<=B&&!(n%2===0&&d===m&&e===-1))put(T(e*d),T(e*(d-1)),unit);
   if(d-2<=A&&!(n%2===0&&d-2===m&&e===-1))put(T(e*(d-2)).map(x=>-x),T(e*(d-3)).map(x=>-x),unit);
  }

  if(middle)for(const e of [1,-1]){
    if(d<=B)put(T(e*d),T(e*(d-1)),unit);
    if(d>=A+3)put(T(e*(d-1)).map(v=>-v),T(e*(d-2)).map(v=>-v),unit);
    else {
     const k=d-1,x=T(e*k).map(v=>-v),sp=p.seen.get(p.key(matmul(S,T(e*k)).map(mod))),missing='s'+sp;
     if(sp.length!==k||sp[0]==='s'||p.seen.get(p.word(missing.slice(0,-1)))!==missing.slice(0,-1))throw Error('missing edge failed at '+[n,d,e,sp]);
     const bits=[...missing].map(a=>a==='s'?'1':'0').join(''),wt=wgt.get(bits),suf=minus(unit,wt);
     const [x0,L]=signedWord(missing,1);
     put(x,matmul(x,inv(L.at(-1))),wt);put(x,matmul(Si,x),suf);
     put(T(e*(d-2)).map(v=>-v),T(e*(d-3)).map(v=>-v),unit);
    }
  }
  for(const {w} of p.queue){if(w.length!==d||!w.includes('s'))continue;
   const bits=[...w].map(x=>x==='s'?'1':'0').join(''),e=w.at(-1)==='p'?1:-1;
   for(const sig of [1,-1]){
    const [x,L]=signedWord(w,sig);let left=early?minus(unit,wgt.get([...bits].reverse().join(''))):wgt.get(bits);
    if(early&&sig===1&&(bits==='1'+z||bits==='01'+'0'.repeat(k-1)))left=plus(left,extra);
    let suf=minus(unit,left);
    if(early&&sig===1&&bits==='101'+'0'.repeat(k-2)){
     suf=minus(suf,extra);put(x,T(e*(d-3)).map(v=>-v),extra);
    }
    put(x,matmul(x,inv(L.at(-1))),left);const del=w[0]==='s'&&w.slice(1).includes('s')?Si:inv(L[0]);put(x,matmul(del,x),suf);
   }
  }
  if(ch.size!==levels[d].size||![...ch.values()].every(v=>eq(v,unit)))throw Error('not all actual children '+[n,d,A,B,ch.size,levels[d].size]);
  for(const [y,v] of pr)if(sign(minus(scale(v,wgt.n),scale(unit,wgt.m)))>0)throw Error('overloaded parent '+[n,d,y]);
  out.push([d,ch.size,pr.size]);
 }
 return [n,A,B,out.length,out.reduce((s,v)=>s+v[1],0),levels.length-5-out.length];
}
const small=read('small-allocations.json'),cert=read('whole-signed-context-certificate.json');
console.log(JSON.stringify(certifyWholeLimit(cert)));
for(let k=4;k<=17;k++)checkWhole(k,small,cert);
for(const n of [0,2,3,4,5,6,7,8])console.log(JSON.stringify(fourth(n)));
const levels=process.argv.slice(2).map(Number);
for(const n of levels.length?levels:Array.from({length:61},(_,i)=>i+4))console.log(JSON.stringify(wholeActual(n,small,cert)));
