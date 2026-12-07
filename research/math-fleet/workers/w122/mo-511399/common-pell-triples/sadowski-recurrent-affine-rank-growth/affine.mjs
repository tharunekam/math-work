import {factorEngine} from '../origin-catalog/origin-catalog.mjs';
import {cfField} from '../sadowski-two-branch-inputs/continued-fractions.mjs';
import {splitSelmer,selmer} from '../sadowski-universal-pell-quadratic/specializations.mjs';

function affineInjections(parameters,factors) {
  const primes = [];
  for (let p = 5; p < 1000; p += 2) {
    let prime = true;
    for (let d = 2; d*d <= p; ++d) if (p%d === 0) prime = false;
    if (prime) primes.push([p,new Set(Array.from({length:p},(_,i)=>i*i%p))]);
  }
  const fibers = new Map();
  for (const t of parameters) {
    const v = BigInt(t), D = 8n + 10n*v - v*v, G = 5n*v*v - 2n*v - 40n;
    const F = v**4n + 76n*v*v + 64n;
    const branch = {'1':1n,v,M:v-4n,L:v+2n,I:v-6n,J:3n*v+4n,G,H:v*v-4n*v-8n,D};
    const values = [-1n,2n,3n,5n,11n,23n,67n,branch.M,branch.L,F,v,G,branch.H,branch.I,branch.J,D,...factors.map(f=>f.reduceRight((n,c)=>n*v+BigInt(c),0n))];
    const basis = [], witnesses = [];
    for (const [p,squares] of primes) {
      const l = BigInt(p);
      const residues = values.map(a=>Number((a%l+l)%l));
      if (residues.includes(0)) continue;
      let row = residues.reduce((acc,r,i)=>acc|(squares.has(r)?0:1<<i),0);
      for (let j=0; j<values.length && row; j++) {
        if (!(row & (1<<j))) continue;
        if (basis[j]) row ^= basis[j];
        else {basis[j]=row; witnesses.push(p);break;}
      }
      if(witnesses.length===values.length) break;
    }
    if(witnesses.length!==values.length) throw Error('specialization square classes at '+v);
    fibers.set(t,{branch, D, P:6n*branch.M*branch.L*F,Q:4n*v*G*G});
  }
  return fibers;
}





function affineCandidates(engine) {
const I=xs=>xs.map(BigInt), abs=n=>n<0n?-n:n,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;},rat=(n,d)=>{if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g]};
const tr=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a;}, add=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))),sc=(a,k)=>tr(a.map(x=>x*k)),mul=(a,b)=>{if(!a.length||!b.length)return [];let r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return tr(r);};
const minus=(a,b)=>add(a,sc(b,-1n)),sq=a=>mul(a,a),prod=(...a)=>a.reduce(mul,[1n]),prim=a=>{if(!a.length)return [];let c=a.reduce(gcd,0n);if(a.at(-1)<0n)c=-c;return a.map(x=>x/c);};
function polyGcd(A,B){let a=prim(A),b=prim(B);while(b.length){while(a.length>=b.length){const h=a.length-b.length;a=prim(minus(sc(a,b.at(-1)),Array(h).fill(0n).concat(sc(b,a.at(-1)))));} [a,b]=[b,a];}return a;}
function div(A,B){let a=[...A],r=Array(Math.max(0,a.length-B.length+1)).fill(0n);while(a.length>=B.length){const k=a.length-B.length;if(a.at(-1)%B.at(-1))throw Error('Gauss division');const c=a.at(-1)/B.at(-1);r[k]=c;for(let j=0;j<B.length;j++)a[k+j]-=c*B[j];tr(a);}if(a.length)throw Error('poly remainder');return tr(r);}
function sf(a){a=prim(a);let q=[1n];while(a.length>1){const b=polyGcd(a,a.slice(1).map((x,i)=>x*BigInt(i+1))),p=div(a,b),g=polyGcd(q,p);q=mul(div(q,g),div(p,g));a=b;}return prim(q);}
function divisors(n){let ds=[1n];for(const[p,e]of engine.factor(n)){let k=1n,old=[...ds];for(let j=0;j<e;j++){k*=p;ds.push(...old.map(d=>d*k));}}return ds;}
function roots(poly){let z=prim(poly),rs=[];if(!z.length)throw Error('unconstrained discriminant');if(z[0]===0n){rs.push([0n,1n]);while(z[0]===0n)z.shift();}if(z.length===1)return rs;const ns=divisors(abs(z[0])),ds=divisors(abs(z.at(-1)));for(const n of ns)for(const d of ds)if(gcd(n,d)===1n)for(let h of [-n,n]){if(z.reduce((a,t,i)=>a+t*h**BigInt(i)*d**BigInt(z.length-1-i),0n)===0n)rs.push([h,d]);}return rs;}
function discs(a,d,n) {
 const b0=add(n,sc(d,7n)),b1=add(sc(d,12n),sc(a,7n)),b2=sc(a,12n);
 const C=add(n,sc(d,8n)),B=add(sc(a,8n),sc(d,19n)),A=add(sc(a,19n),sc(d,12n)),T=sc(a,12n);
 return [minus(sq(b1),sc(mul(b0,b2),4n)),[prod(A,A,B,B),sc(prod(T,B,B,B),-4n),sc(prod(A,A,A,C),-4n),sc(prod(T,T,C,C),-27n),sc(prod(T,A,B,C),18n)].reduce(add,[])];
}
const events=[[-1,2,-1,1],[-1,1,-1,1],[-7,12,-1,1],[-1,3,-1,3],[-1,4,-1,4]].map(I),candidates=new Map(),proof=[];
function save(a,d,k,src){if(a===0n||k===0n)return;let g=gcd(gcd(a,d),k);if(k<0n)g=-g;let row=[a/g,d/g,k/g],id=String(row);if(!candidates.has(id))candidates.set(id,{row,src:[]});candidates.get(id).src.push(src);}
for(let j=0;j<events.length;j++){
 const[r,s,u,w]=events[j],k=s*w;
 for(let i=0;i<j;i++){const[R,S,U,W]=events[i];const [an,ad]=rat((U*w-u*W)*S*s,(R*s-r*S)*w*W);save(an*k,u*s*ad-r*w*an,ad*k,'cross '+i+','+j);}
 const Ds=discs([0n,k],[u*s,-r*w],[k]);
 for(let f=0;f<2;f++){let rr=roots(Ds[f]);proof.push(['cross '+j+' tangent '+f,prim(Ds[f]).map(String),rr.map(e=>e.map(String))]);for(const[an,ad]of rr)save(an*k,u*s*ad-r*w*an,ad*k,'cross '+j+' tangent '+f);}
}
const both=discs([12n],[7n,-2n],[0n,0n,1n])[1],rr=roots(both);proof.push(['two tangencies',prim(both).map(String),rr.map(e=>e.map(String))]);for(const[r,s]of rr)if(r)save(12n*s*s,7n*s*s-2n*r*s,r*r,'two tangencies');
// Remainders of B,C on 33t²+46t+17 are linear in (a,d,1), calculated using fraction-free polynomial remainders.
const S=I([17,46,33]);
function remMod(v){
 let h=[...v];while(h.length>=3){const k=h.length-3;h=minus(sc(h,33n),Array(k).fill(0n).concat(sc(S,h.at(-1))));}return [h[0]||0n,h[1]||0n];}
for(const[type,g]of [['B',I([7,12])],['C',I([8,19,12])]]){
 let n=g.length;const ca=remMod([0n,...g]),cd=remMod(g).map(x=>33n*x),ce=I([Number(33n**BigInt(n-1)),0]);const det=ca[0]*cd[1]-cd[0]*ca[1];if(!det)throw Error('dependent Pell pair');save(-ce[0]*cd[1],ce[0]*ca[1],det,'Pell '+type);proof.push(['Pell '+type,[ca,cd,ce].map(p=>p.map(String))]);
}
let out=[];
for(const {row,src}of candidates.values()){let[a,d,k]=row,A=[d+k,a],B=add([k],mul([d,a],I([7,12]))),C=add([k],mul([d,a],I([8,19,12]))),W=sf(prod(A,B,C)),cl=polyGcd(W,S).length-1,b=W.length-1-cl,g=b-1;if(g<=1)out.push({row:row.map(String),genus:g,rad:W.map(String),sources:src});}
return {candidateCount:candidates.size,proof,results:out};
}

function affineHeight(cfField,row,ps,constant) {
 const abs=n=>n<0n?-n:n, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;};
 const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
 const sc=(a,x)=>trim(a.map(u=>u*x)), sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,j)=>(a[j]||0n)-(b[j]||0n)));
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);};
 const pow2=a=>mul(a,a),poly=f=>f.map(BigInt);
 function quotient(a,b){let h=[...a],q=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(h.length>=b.length){const k=h.length-b.length;if(h.at(-1)%b.at(-1))return null;const lead=h.at(-1)/b.at(-1);q[k]=lead;for(let j=0;j<b.length;j++)h[j+k]-=lead*b[j];trim(h);}return h.length?null:q;}
 const D=poly([8,10,-1]),M=poly([-4,1]),L=poly([2,1]),F=poly([64,0,76,0,1]),v=poly([0,1]),G=poly([-40,-2,5]),H=poly([-8,-4,1]),I=poly([-6,1]),J=poly([4,3]),N=poly([-8,-6,1]);
 const [aa,dd,kk]=row.map(BigInt),tw=ps.map(poly),T=sc(tw.reduce(mul),BigInt(constant)),base=mul(D,T);
 const p=sc([base,M,L,F].reduce(mul),6n),q=sc([base,v,G,G].reduce(mul),4n),prod=mul(p,q);
 const factors={D,M,L,F,v,G,H,I,J,...Object.fromEntries(tw.map((p,i)=>['new'+i,p]))},f=cfField(29),red=a=>a.map(t=>Number((t%29n+29n)%29n));
 let n=[T,F,G,sub(sc(D,kk+dd),sc(N,-aa))].reduce(mul),d=[kk],out=[];
 for(let step=0;step<2;step++){
  let N=pow2(sub(pow2(n),mul(prod,pow2(d)))),den=sc([n,d,sub(n,mul(p,d)),sub(n,mul(q,d))].reduce(mul),4n);
  const cancel=[];
  for(const [name,h] of Object.entries(factors)){let e=0;for(;;){const nn=quotient(N,h),dd=quotient(den,h);if(!nn||!dd)break;N=nn;den=dd;e++;}if(e)cancel.push([name,e]);}
  const c=[...N,...den].reduce(gcd,0n);n=N.map(t=>t/c);d=den.map(t=>t/c);
  if(n.at(-1)%29n===0n||d.at(-1)%29n===0n||f.gd(red(n),red(d)).length!==1)throw Error('polynomial reduction');
  out.push({multiple:2**(step+1),degrees:[n.length-1,d.length-1],cancel});
 }
 return {children:out,height:[12+Math.max(d.length-1,n.length-13),16]};
}

function affineParity(cfField,row,factors,constant){
 let f=cfField(29),{m,mu,ad,su,sqf,gd,dv,sc}=f;
 let D=[8,10,-1].map(m),N=[-8,-6,1].map(m),F=[64,0,76,0,1],G=[-40,-2,5].map(m);
 let p=sc([D,[-4,1].map(m),[2,1],F].reduce(mu),6),q=sc([D,[0,1],G,G].reduce(mu),4);
 let T=sc(factors.map(r=>r.map(m)).reduce(mu),m(constant)),[a,d,k]=row.map(Number),inv=Array.from({length:29},(_,j)=>j).find(x=>m(x*k)===1),z=sc([F,G,ad(sc(D,k+d),sc(N,a))].reduce(mu),inv);
 const tor=(P,Q)=>[[mu(P,Q),sc(P,-1)],[P,mu(P,su(P,Q))]],basis=[[0],[-56,2,1],[-24,-14,3]].map(A=>[F,G,ad(D,A.map(m))].reduce(mu));
 const ext=[...tor(p,q),...basis.concat([z]).map(y=>[y,su(y,p)])],tw=[...tor(mu(T,p),mu(T,q)),[mu(T,z),mu(T,su(z,p))]];
 function masks(flags,ignore){let accepted=[];for(let b=0;b<1<<flags.length;b++){let a=[[1],[1]];for(let j=0;j<flags.length;j++)if(b>>j&1)for(let i=0;i<2;i++)a[i]=sqf(mu(a[i],flags[j][i]));if(a.every(x=>dv(x,gd(x,ignore))[0].length===1))accepted.push(b);}return accepted;}
 return {primitive:masks(tw,[1]),saturation:masks(ext,T)};
}

function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}

function affineChecks(expected) {
 const first=affineCandidates(factorEngine());
 if(JSON.stringify(first)!==JSON.stringify(expected.classification))throw Error('rational polynomial classification');
 const nontrivial=first.results.filter(v=>v.genus===1);
 if(nontrivial.length!==5||expected.loci.length!==5||nontrivial.some((r,j)=>String(r.row)!==String(expected.loci[j].row)||String(r.rad)!==String(expected.loci[j].rad)))throw Error('genus-one coverage');
 const loci=expected.loci, good=expected.loci.filter(r=>r.genusOneRankPositive),a=cfField(29);
 const totals=[];
 for(const z of good) {
  const v=BigInt(z.v), vf=affineInjections([z.v],z.factors).get(z.v), base=vf.D*BigInt(z.kappa)*z.factors.reduce((a,b)=>a*b.reduceRight((s,c)=>s*v+BigInt(c),0n),1n);
  const rt=[0n,vf.P*base,vf.Q*base].sort((a,b)=>a<b?-1:1),p=rt[1]-rt[0],q=rt[2]-rt[0],g=base<0n?-base:base,engine=factorEngine();
  const factored={factor(n){if(n%g)throw Error('scale');const m=new Map(engine.factor(n/g));for(const [ell,e]of engine.factor(g))m.set(ell,(m.get(ell)||0)+e);return m;}};
  const S=splitSelmer(p,q,factored),S2=selmer({p:String(p),q:String(q),primes:S.support});
  if(S.rankUpper!==1||S2.rankBound!==1)throw Error('twist ranks');
  const ht=affineHeight(cfField,z.row,z.factors,z.kappa),m=affineParity(cfField,z.row,z.factors,z.kappa);
  if(String(ht.height)!==String(z.height)||JSON.stringify(m)!=='{"primitive":[0],"saturation":[0]}')throw Error('height and saturation');
  totals.push({row:z.row,v:z.v,height:ht.height,local:S2.local.reduce((n,i)=>n+i.witnesses.length,0)});
 }
 const poly=(r)=>{const d=[8,10,-1],n=[-8,-6,1],a=Array(5).fill(0);let [c,b,h]=r.rad.map(Number);for(let i=0;i<3;i++)for(let j=0;j<3;j++)a[i+j]+=r.content*(c*d[i]*d[j]+b*d[i]*n[j]+h*n[i]*n[j]);return a;};
 const mod=(v,m)=>(v%m+m)%m;
 for(const r of loci){
  const quartic=poly(r);
  if(String(quartic)!==String(r.raw))throw Error('quartic coefficients');
  if(r.factors){let product=[r.kappa];for(let f of r.factors){let a=Array(product.length+f.length-1).fill(0);for(let i=0;i<product.length;i++)for(let j=0;j<f.length;j++)a[i+j]+=product[i]*f[j];product=a;}if(String(product)!==String(quartic))throw Error('twist factorization');}
  const pts=r.parameters??[];
  for(const [n,d] of pts){let h=quartic.reduce((s,c,i)=>s+BigInt(c)*BigInt(n)**BigInt(i)*BigInt(d)**BigInt(4-i),0n);if(h<=0n||isqrt(h)**2n!==h)throw Error('parameter witness');}
  for(const [p,expected] of r.goodCounts??[]){const f=cfField(p),q=quartic.map(f.m);if(!q[4]||f.gd(q,q.slice(1).map((n,i)=>n*(i+1)%p)).length!==1)throw Error('bad point-count prime');const squares=new Set(Array.from({length:p},(_,i)=>i*i%p));let count=squares.has(q[4])?2:0;for(let x=0;x<p;x++){const y=q.reduceRight((n,c)=>(n*x+c)%p,0);count+=y===0?1:squares.has(y)?2:0;}if(count!==expected)throw Error('point count');}
 }
 const obstructed=loci[1],R=poly(obstructed),sq9=new Set([0,1,4,7]);
 const evalHom=(a,x,z,p)=>mod(a.reduce((s,c,i)=>s+c*x**i*z**(4-i),0),p);
 for(let j=0;j<9;j++)if(sq9.has(evalHom(R,j,1,9))||(j%3===0&&sq9.has(evalHom(R,1,j,9))))throw Error('modulo 9');
 const local=(a,b,d,p,e)=>{const m=p**e,squares=new Set(Array.from({length:m},(_,i)=>i*i%m));function hit(x,z){const h=x*x%m,k=z*z%m;return squares.has(mod(d*(h*h%m)+a*(h*k%m)+(b/d)*(k*k%m),m));}for(let i=0;i<m;i++)if(hit(i,1)||(i%p===0&&hit(1,i)))return true;return false;};
 for(const d of [-1,2])if(local(10,-32,d,3,4))throw Error('rank-zero covering 3');
 for(const d of [-1,2,-2,3,-3,6,19,-19,38,-57,114,-114])if(local(-20,228,d,2,7))throw Error('rank-zero covering 2');
 const ff=cfField(5),h0=[64,-128,-84,16,1].map(ff.m);let v0=[1];for(let i=0;i<25;i++)v0=ff.dv(ff.mu(v0,[0,1]),h0)[1];if(ff.gd(ff.su(v0,[0,1]),h0).length!==1)throw Error('irreducible quartic');
 return {affineCandidateCount:first.candidateCount,smallGenusLines:first.results.length,twists:totals};
}

export {affineChecks};
