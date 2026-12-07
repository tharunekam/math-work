import {factorEngine} from '../origin-catalog/origin-catalog.mjs';
import {cfField} from '../sadowski-two-branch-inputs/continued-fractions.mjs';
import {splitSelmer,selmer} from '../sadowski-universal-pell-quadratic/specializations.mjs';

function universalFibers(parameters) {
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
    const values = [-1n,2n,3n,5n,11n,23n,67n,branch.M,branch.L,F,v,G,branch.H,branch.I,branch.J,D,8n+22n*v-v*v];
    const basis = [], witnesses = [];
    for (const [p,squares] of primes) {
      const l = BigInt(p);
      const residues = values.map(a=>Number((a%l+l)%l));
      if (residues.includes(0)) continue;
      let row = residues.reduce((acc,r,i)=>acc|(squares.has(r)?0:1<<i),0);
      for (let j=0; j<17 && row; j++) {
        if (!(row & (1<<j))) continue;
        if (basis[j]) row ^= basis[j];
        else {basis[j]=row; witnesses.push(p);break;}
      }
      if(witnesses.length===17) break;
    }
    if(witnesses.length!==17) throw Error('specialization square classes at '+v);
    fibers.set(t,{branch, D, P:6n*branch.M*branch.L*F,Q:4n*v*G*G});
  }
  return fibers;
}



function quarterParity(){
 const f=cfField(29),{ad,su,mu,m,sc,sqf,gd,dv}=f,D=[8,10,-1].map(m),G=[-40,-2,5].map(m),F=[64,0,76,0,1].map(m);
 const p=sc(mu(mu(mu(D,[-4,1].map(m)),[2,1]),F),6),q=sc(mu(mu(D,[0,1]),mu(G,G)),4);
 const A=[[0],[-56,2,1],[-24,-14,3]],X=A.map(v=>mu(mu(F,G),ad(D,v.map(m))));
 const raw=[[mu(p,q),sc(p,-1)],[p,mu(p,su(p,q))],...X.map(x=>[x,su(x,p)]),[sc(mu(mu(D,F),G),8),su(sc(mu(mu(D,F),G),8),p)]];
 let fs={'1':[1],v:[0,1],M:[-4,1].map(m),L:[2,1],I:[-6,1].map(m),J:[4,3],D,G,H:[-8,-4,1].map(m)},T=mu(D,[8,22,-1].map(m));function offD(z){let u=sqf(z);return dv(u,gd(u,T))[0]}
 let classes=[[[],[]]],bad=[];for(let bits=0;bits<64;bits++){let t=[[1],[1]];for(let j=0;j<6;j++)if(bits>>j&1)for(let k=0;k<2;k++)t[k]=sqf(mu(t[k],raw[j][k]));let mask=t.map(offD);if(mask.every(v=>v.length===1))bad.push(bits)}return {prime:29,classes:64,zeroModuloD:bad,legs:raw.map(a=>a.map(offD))};
}

function quarterHeight(cfField) {
 const abs=n=>n<0n?-n:n, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;};
 const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
 const sc=(a,x)=>trim(a.map(u=>u*x)), sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,j)=>(a[j]||0n)-(b[j]||0n)));
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);};
 const pow2=a=>mul(a,a),poly=f=>f.map(BigInt);
 function quotient(a,b){let h=[...a],q=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(h.length>=b.length){const k=h.length-b.length;if(h.at(-1)%b.at(-1))return null;const lead=h.at(-1)/b.at(-1);q[k]=lead;for(let j=0;j<b.length;j++)h[j+k]-=lead*b[j];trim(h);}return h.length?null:q;}
 const D=poly([8,10,-1]),M=poly([-4,1]),L=poly([2,1]),F=poly([64,0,76,0,1]),v=poly([0,1]),G=poly([-40,-2,5]),H=poly([-8,-4,1]),I=poly([-6,1]),J=poly([4,3]),T=poly([8,22,-1]);
 const p=sc([T,M,L,F].reduce(mul),6n),q=sc([T,v,G,G].reduce(mul),4n),prod=mul(p,q);
 const factors={D,M,L,F,v,G,H,I,J,T},f=cfField(29),red=a=>a.map(t=>Number((t%29n+29n)%29n));
 let n=sc([T,F,G].reduce(mul),3n),d=[4n],out=[];
 for(let step=0;step<2;step++){
  let N=pow2(sub(pow2(n),mul(prod,pow2(d)))),den=sc([n,d,sub(n,mul(p,d)),sub(n,mul(q,d))].reduce(mul),4n);
  const cancel=[];
  for(const [name,h] of Object.entries(factors)){let e=0;for(;;){const nn=quotient(N,h),dd=quotient(den,h);if(!nn||!dd)break;N=nn;den=dd;e++;}if(e)cancel.push([name,e]);}
  const c=[...N,...den].reduce(gcd,0n);n=N.map(t=>t/c);d=den.map(t=>t/c);
  if(n.at(-1)%29n===0n||d.at(-1)%29n===0n||f.gd(red(n),red(d)).length!==1)throw Error('polynomial reduction');
  out.push({multiple:2**(step+1),degrees:[n.length-1,d.length-1],cancel});
 }
 if(Math.max(d.length-1,n.length-9)!==16)throw Error('canonical height');
 return out;
}

function arithmeticQuartic(){
 function isSquareMod(n,p,squares){return squares.has(Number((n%BigInt(p)+BigInt(p))%BigInt(p)));}
 function locallySoluble(coeff,p,e){const m=p**e,M=BigInt(m),squares=new Set(Array.from({length:m},(_,i)=>i*i%m));function hit(i,j){const a=BigInt(i),b=BigInt(j),v=coeff[0]*a**4n+coeff[1]*a*a*b*b+coeff[2]*b**4n;return isSquareMod(v,m,squares);}
 for(let k=0;k<m;k++)if(hit(k,1))return true;for(let k=0;k<m;k+=p)if(hit(1,k))return true;return false;}
 if(locallySoluble([33n,-876n,6372n],3,4)||locallySoluble([33n,-134274n,306778209n],23,3))throw Error('constant quartic obstruction');
 const points=[[1,1,0,1],[3,1,1,36],[11,3,1,12],[33,1,1,6],[43,1,1,4],[129,1,1,6],[473,0,1,3],[1419,1,1,36]];
 for(const row of points) {const [d,m,e,y]=row.map(BigInt);if(y*y!==d*m**4n-126n*m*m*e*e+(4257n/d)*e**4n)throw Error('isogeny covering');}
 for(const d of [-1n,2n,3n,-3n,6n,-6n])if(locallySoluble([d,252n,-1152n/d],3,4))throw Error('dual covering');
 const counts=[5,7].map(p=>{let n=1;for(let x=0;x<p;x++)for(let y=0;y<p;y++)if((y*y-x*(x*x-126*x+4257))%p===0)n++;return n;});
 if(String(counts)!=='6,8')throw Error('finite torsion control');
 return {parameterCurveRank:2,torsion:2,rankImages:[8,2],badConstantDenominators:[81,12167]};
}

function verifyGeometric() {
 const v=-59n, f=universalFibers([Number(v)]).get(Number(v)),T=8n+22n*v-v*v;
 const roots=[0n,T*f.P,T*f.Q].sort((a,b)=>a<b?-1:1),p=roots[1]-roots[0],q=roots[2]-roots[0];
 if(p!==1272817697888646n||q!==1616972104469930n)throw Error('specialized twist roots');
 const first=splitSelmer(p,q,factorEngine()),second=selmer({p:String(p),q:String(q),primes:first.support});
 const local=second.local.reduce((n,x)=>n+x.witnesses.length,0);
 if(first.rankUpper!==1||second.rankBound!==1||local!==33)throw Error('twist rank upper bounds');
 const parity=quarterParity();if(parity.zeroModuloD.length!==1||parity.zeroModuloD[0]!==0)throw Error('quadratic saturation');
 return {quartic:arithmeticQuartic(),twistSpecialization:String(v),rankUpper:first.rankUpper,localWitnesses:local,parityMasks:parity.classes,doubling:quarterHeight(cfField)};
}

export {verifyGeometric};
