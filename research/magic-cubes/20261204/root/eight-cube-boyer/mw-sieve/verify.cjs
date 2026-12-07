'use strict';
const D=1147627,A=240597;
const basis=[[320268,1,179670348,1],[1059348,1,1090069092,1],[13771524,1,51106125564,1],[2703801,25,3297904299,125]];
function mod(a,p){const x=a%p;return x<0?x+p:x;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function lcm(a,b){return a/gcd(a,b)*b;}
function prime(n){if(n<2)return false;for(let k=2;k*k<=n;k++)if(!(n%k))return false;return true;}
function field(p){
 if(!prime(p)||p%6!==1||D%p===0)throw Error('prime of bad or unsupported reduction');
 const iv=new Uint32Array(p);iv[1]=1;for(let j=2;j<p;j++)iv[j]=mod(-Math.floor(p/j)*iv[p%j],p);
 const cube=new Uint8Array(p);for(let j=0;j<p;j++)cube[(j*j%p)*j%p]=1;
 const mk=(x,y)=>1+x*p+y;
 function add(P,Q){if(!P)return Q;if(!Q)return P;
  const x=Math.floor((P-1)/p),y=(P-1)%p,u=Math.floor((Q-1)/p),v=(Q-1)%p;
  if(x===u&&!( (y+v)%p))return 0;
  const slope=x===u?3*(x*x%p)*iv[2*y%p]%p:mod((v-y)*iv[mod(u-x,p)],p);
  const w=mod(slope*slope-x-u,p);return mk(w,mod(slope*(x-w)-y,p));
 }
 function mul(P,n){let r=0;while(n){if(n%2)r=add(r,P);P=add(P,P);n=Math.floor(n/2);}return r;}
 const gs=basis.map(([x,v,y,w])=>{if(v%p===0)return 0;
  const u=(x%p)*iv[v%p]%p,z=(y%p)*iv[w%p]%p;
  if(mod((u*u%p)*u-(432*(D%p)**2)%p-z*z,p)!==0)throw Error('basis off curve');return mk(u,z);});
 function accept(P){if(!P)return true;const x=Math.floor((P-1)/p),y=(P-1)%p;
  if(!x)return true;const b=mod((y-36*(D%p))*iv[6*x%p],p);
  return !!cube[mod((b*b%p)*b-A,p)];}
 function subgroup(gs){const pts=[0],S=new Set(pts);
  for(const G of gs){if(S.has(G))continue;const old=pts.slice();let Q=G;
   while(!S.has(Q)){for(const P of old)pts.push(add(P,Q));Q=add(Q,G);}
   for(const P of pts)S.add(P);
  }return pts;}
 const H=subgroup(gs),n=H.length;let exp=1;const order=gs.map(G=>{let ord=n,t=n;
  for(let f=2;f*f<=t;f++)if(t%f===0){while(t%f===0)t/=f;while(ord%f===0&&mul(G,ord/f)===0)ord/=f;}
  if(t>1)while(ord%t===0&&mul(G,ord/t)===0)ord/=t;
  exp=lcm(exp,ord);return ord;});
 function quotient(M){
  const K=subgroup(gs.map(G=>mul(G,M))),coset=new Map(),reps=[],ok=[];
  for(const P of H){if(coset.has(P))continue;const j=reps.length;reps.push(P);let good=false;
   for(const T of K){const W=add(P,T);coset.set(W,j);if(accept(W))good=true;}ok.push(+good);}
  if(coset.size!==n||reps.length*K.length!==n)throw Error('coset mismatch');
  const allow=ok.reduce((a,b)=>a+b,0);
  if(allow===ok.length)return null;
  const step=gs.map(G=>reps.map(P=>coset.get(add(P,G))));
  return {p,n,exp,order,kernel:K.length,q:ok.length,allow,step,ok};
 }
 return {p,n,exp,order,allowed:H.filter(accept).length,quotient,gs,mul,add,accept,H};
}

function cubicField(p){
 if(!prime(p)||p%6!==1||D%p===0)throw Error('prime of bad or unsupported reduction');
 const iv=new Int32Array(p);iv[1]=1;for(let j=2;j<p;j++)iv[j]=mod(-Math.floor(p/j)*iv[p%j],p);
 const d=D%p,cubes=new Uint8Array(p);for(let j=0;j<p;j++)cubes[j*j%p*j%p]=1;
 function norm(X,Y,Z){X=mod(X,p);Y=mod(Y,p);Z=mod(Z,p);
   if(Z){const v=iv[Z];return 1+(X*v%p)*p+Y*v%p;}
   if(!X)throw Error('zero projective point');return 1+p*p+Y*iv[X]%p;
 }
 const O=norm(1,-1,0);
 function pt(P){if(P>p*p)return [1,P-1-p*p,0];return [Math.floor((P-1)/p),(P-1)%p,1];}
 const tr=(a,b,c)=>mod((a[0]*b[0]%p)*c[0]+(a[1]*b[1]%p)*c[1]-d*((a[2]*b[2]%p)*c[2]%p),p);
 function add(I,J){if(I===O)return J;if(J===O)return I;const P=pt(I),Q=pt(J);let R;
  if(I===J){const v=P[0]?[-P[1]*P[1]%p,P[0]*P[0]%p,0]:[1,0,0];
    if(tr(P,P,v))throw Error('wrong tangent direction');
    if(!P[2]){
      // At infinity the tangent direction (0,0,1) is independent of P.
      v[0]=v[1]=0;v[2]=1;
    }
    const w=tr(v,v,v),k=3*tr(P,v,v);R=P.map((x,i)=>w*x-k*v[i]);
  }else{const a=tr(P,P,Q),b=tr(P,Q,Q);R=P.map((x,i)=>b*x-a*Q[i]);}
  return norm(R[1],R[0],R[2]);
 }
 const gs=basis.map(([xn,xd,yn,yd])=>{if(xd%p===0)return O;
   const x=(xn%p)*iv[xd%p]%p,y=(yn%p)*iv[yd%p]%p;
   const id=norm(y+36*d,36*d-y,6*x);const P=pt(id);if(tr(P,P,P))throw Error('basis off Fermat cubic');return id;});
 function accept(I){const [x,y,z]=pt(I);return !!cubes[mod(-(y*y%p)*y-(A%p)*z,p)];}
 function mult(P,k){let V=O;while(k){if(k%2)V=add(V,P);P=add(P,P);k=Math.floor(k/2);}return V;}
 function span(vecs){const H=[O],seen=new Set(H);for(const G of vecs){if(seen.has(G))continue;
   const prev=H.slice();let d=G;while(!seen.has(d)){for(const v of prev)H.push(add(v,d));d=add(d,G);}
   for(const v of H)seen.add(v);}return H;}
 function rule(M){
  const H=span(gs),K=span(gs.map(G=>mult(G,M))),qmap=new Map(),qreps=[],ok=[];
  for(const y of H){if(qmap.has(y))continue;const idx=qreps.length;qreps.push(y);let s=false;
   for(const k of K){const z=add(y,k);qmap.set(z,idx);if(accept(z))s=true;}ok.push(+s);}
  const step=gs.map(g=>qreps.map(y=>qmap.get(add(y,g))));
  if(H.length!==qmap.size||H.length!==K.length*ok.length)throw Error('wrong coset decomposition');
  return {p,n:H.length,q:ok.length,kernel:K.length,allow:ok.reduce((a,b)=>a+b,0),step,ok};
 }
 return {O,gs,pt,add,mult,span,accept,rule};
}

function sieve(M,rs){
 const N=M**4,alive=new Uint8Array(N).fill(1),out=[];let total=N;
 for(const f of rs){let k=0,before=total;
  const [s,t,u,v]=f.step;let i0=0;
  for(let a=0;a<M;a++,i0=s[i0]){let i1=i0;
   for(let b=0;b<M;b++,i1=t[i1]){let i2=i1;
    for(let c=0;c<M;c++,i2=u[i2]){let z=i2;
     for(let d=0;d<M;d++,k++,z=v[z])if(alive[k]&&!f.ok[z]){alive[k]=0;total--;}
  }}}
  if(k!==N)throw Error('incorrect cyclic enumeration');
  out.push({p:f.p,order:f.n,exponent:f.exp,kernel:f.kernel,quotient:f.q,permitted:f.allow,before,after:total});
 }
 if(!alive[0]||!alive[M**3]||!alive[M**2])throw Error('known points removed');
 return {alive,out,total};
}

function unpack(index,M){const v=[0,0,0,0];for(let i=3;i>=0;i--){v[i]=index%M;index=Math.floor(index/M);}return v;}
function liftClasses(classes,old,M){const t=M/old;if(!Number.isInteger(t))throw Error('nonmultiple modulus');
 const out=[];for(const v of classes)for(let i=0;i<t;i++)for(let j=0;j<t;j++)for(let k=0;k<t;k++)for(let l=0;l<t;l++)
    out.push([v[0]+old*i,v[1]+old*j,v[2]+old*k,v[3]+old*l]);return out;}
function evaluator(rule,M){
 const order=[],pow=rule.step.map(s=>{
   let n=1,z=s[0];while(z!==0){z=s[z];n++;if(n>s.length)throw Error('invalid translation');}order.push(n);
   const f=[Uint32Array.from(s)];for(let bit=2;bit<n;bit*=2){
     const last=f.at(-1),a=new Uint32Array(s.length);for(let k=0;k<a.length;k++)a[k]=last[last[k]];f.push(a);}
   return f;
 });
 return v=>{let z=0;for(let i=0;i<4;i++){let n=v[i]%order[i],bit=0;
   while(n){if(n%2)z=pow[i][bit][z];n=Math.floor(n/2);bit++;}}return !!rule.ok[z];};
}
function thin(classes,M,rs){
 const stages=[];for(const r of rs){const before=classes.length,permit=evaluator(r,M);classes=classes.filter(permit);
 if(classes.length!==before)stages.push({p:r.p,exp:r.exp,group:r.n,quotient:r.q,kernel:r.kernel,permitted:r.allow,before,after:classes.length});}
 return {classes,stages};
}

function inverseMod(a,n){for(let x=0;x<n;x++)if(a*x%n===1%n)return x;throw Error('no inverse');}
function combine(A,m,B,n){
 const g=gcd(m,n),M=lcm(m,n),i=inverseMod(m/g,n/g),by=new Map();
 const key=v=>v.map(x=>x%g).join(',');
 for(const b of B){const k=key(b);if(!by.has(k))by.set(k,[]);by.get(k).push(b);}
 const out=[];for(const a of A)for(const b of by.get(key(a))||[]){
  const v=a.map((x,j)=>x+m*mod((b[j]-x)/g*i,n/g));if(v.some((x,j)=>x%m!==a[j]||x%n!==b[j]||x<0||x>=M))throw Error('CRT mismatch');
  out.push(v);
 }return {M,classes:out};
}

function replay(cert,engine) {
 const known=[[0,0,0,0],[0,1,0,0],[1,0,0,0]],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const get=(p,M)=>engine==='fermat'?cubicField(p).rule(M):field(p).quotient(M);
 const ruleList=(primes,M)=>primes.map(p=>{const rule=get(p,M);if(!rule)throw Error('trivial replay rule');return rule;});
 const m=cert.base.M, s=sieve(m,ruleList(cert.base.primes,m));
 const c=[];for(let i=0;i<s.alive.length;i++)if(s.alive[i])c.push(unpack(i,m));
 const compact=stages=>stages.map(r=>({p:r.p,remaining:r.after}));
 const report=[{M:m,remaining:c.length,filters:compact(s.out),classes:c}];
 let prev=null;for(const record of cert.lift){const a=liftClasses(c,m,record.M);
   const t=thin(a,record.M,ruleList(record.primes,record.M));
   report.push({M:record.M,remaining:t.classes.length,filters:compact(t.stages),classes:t.classes});
   prev=prev?combine(prev.classes,prev.M,t.classes,record.M):{M:record.M,classes:t.classes};
 }
 const j=cert.join;
 if(prev.M!==j.M)throw Error('invalid join modulus');
 let T=thin(prev.classes,j.M,ruleList(j.primes,j.M));report.push({M:j.M,before:prev.classes.length,remaining:T.classes.length,filters:compact(T.stages),classes:T.classes});
 if(!same(T.classes.slice().sort(),known.slice().sort()))throw Error('unexpected primary residue classes');
 return {engine,replay:report,classes:T.classes};
}

function runProof(cert,model) {
 if(!['fermat','weierstrass'].includes(model))throw Error('unknown arithmetic');
 const first=replay(cert,model),known=first.classes, sorted=v=>v.map(r=>r.join(',')).sort().join(';');
 const stages=[],pseq=(p,M)=>model==='fermat'?cubicField(p).rule(M):field(p).quotient(M);
 let L=cert.join.M;
 for(const step of cert.stages){
   if(step.base!==L)throw Error('wrong base modulus');
   let newbase=L;const proofs=[];
   for(const fact of step.factors){const t=fact.v, M=L*t,count=known.length*t**4;
     const start=fact.primes.slice(0,5),filters=start.map(p=>evaluator(pseq(p,M),M)),counts=start.map(()=>0);let remain=[];
     for(const w of known)for(let a=0;a<t;a++)for(let b=0;b<t;b++)for(let c=0;c<t;c++)for(let d=0;d<t;d++){
       const row=[w[0]+a*L,w[1]+b*L,w[2]+c*L,w[3]+d*L];let n=0;
       for(;n<filters.length;n++){if(!filters[n](row))break;counts[n]++;}
       if(n===filters.length)remain.push(row);
     }
     const trail=start.map((p,i)=>({p,remaining:counts[i]}));
     for(const p of fact.primes.slice(start.length)){const q=pseq(p,M),test=evaluator(q,M);remain=remain.filter(test);
       trail.push({p,remaining:remain.length});}
     if(sorted(remain)!==sorted(known))throw Error('unexpected lifted classes '+M);
     proofs.push({modulus:M,starting_classes:count,survivors:remain,filters:trail});
     newbase=lcm(newbase,M);
   }
   // Different center vectors stay distinct modulo their shared certified modulus.
   stages.push({base:L,lifts:proofs,combined_modulus:newbase});L=newbase;
 }
 const final=BigInt(L),bound=final-2n;
 return {arithmetic:model,primary:first,stages,final_modulus:String(final),coefficient_bound:String(bound),
         box_size:String((bound*2n+1n)**4n),final_classes:known};
}
function checkRationalInputs(){
 for(const entry of basis){const [x,v,y,w]=entry.map(BigInt),d=BigInt(D);
  if(y*y*v**3n!==(x**3n-432n*d*d*v**3n)*w*w)throw Error('rational basis point off curve');}
 for(const [i,row] of [[0,[51,72,115]],[1,[162,165,178]]]){
  const [x,v,y,w]=basis[i].map(BigInt),[a,b,c]=row.map(BigInt),d=BigInt(D);
  if(6n*x*b*w!==(y-36n*d*w)*v||6n*x*c*w!==(y+36n*d*w)*v||
    b**3n-a**3n!==BigInt(A)||c**3n-b**3n!==d)throw Error('known row mismatch');}
}

const fs=require('node:fs'),path=require('node:path');
const model=process.argv[2]||'weierstrass';checkRationalInputs();
const certificate=JSON.parse(fs.readFileSync(path.join(__dirname,'certificate.json'),'utf8'));
console.log(JSON.stringify(runProof(certificate,model),null,2));
