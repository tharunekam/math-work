import { readFileSync } from 'node:fs';
import { verifyCovariants } from '../fixed-sum-descent/covariants.mjs';

// Targets surviving the complete primitive-RHS analysis in this directory.
const targets = new Map([[-129,[7396]],[-194,[9409]],[-89,[71289]],
  [152,[3249]],[206,[9,169]],[227,[51529,206116]],[72,[9]]]);

// Pairs [n,d] below are exact, normalized rational endpoints. The two real
// roots are bracketed using only signs. Vieta gives a positive lower bound
// for the squared imaginary part of the remaining conjugate pair.
function continuedQuartic(row,Hlist,decimalPower){
 const F=row.F.map(BigInt), G=row.G.map(BigInt), j=BigInt(row.j), B=BigInt(row.B),wanted=new Set(Hlist.map(String));
 const maxH=Hlist.map(BigInt).reduce((a,b)=>a>b?a:b),abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
 const at=(f,x,y)=>f.reduce((s,c,i)=>s+c*x**BigInt(4-i)*y**BigInt(i),0n);
 const evalF=(x,y)=>at(F,x,y);
 const frac=(n,d=1n)=>{if(!d)throw Error('interval denominator');if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return[n/g,d/g]};
 const add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]),
    div=(a,b)=>frac(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-a[1]*b[0],min=(a,b)=>cmp(a,b)<0n?a:b,max=(a,b)=>cmp(a,b)>0n?a:b;
 // Cauchy's root bound and a rational dyadic mesh initial window.
 const R=2n+F.slice(1).map(abs).reduce((a,b)=>a>b?a:b)/abs(F[0]);
 const starts=[];let prev=evalF(-16n*R,16n);
 for(let k=-16n*R;k<16n*R;k++){const next=evalF(k+1n,16n);if(!prev||!next)throw Error('rational endpoint');if((prev<0n)!==(next<0n))starts.push({l:k,d:16n,negativeLeft:prev<0n});prev=next;}
 if(starts.length!==2)throw Error('two isolating intervals required');
 function refine(initial,count){let {l,d,negativeLeft}=initial;for(let i=0;i<count;i++){const mid=2n*l+1n;d*=2n;const value=evalF(mid,d);if(!value)throw Error('rational root');l=(value<0n)===negativeLeft?mid:mid-1n;}return{l,d,negativeLeft};}
 // Refine the two sign-changing intervals and certify the other roots are nonreal.
 const fixed=starts.map(x=>refine(x,24)),ends=fixed.map(({l,d})=>[frac(l,d),frac(l+1n,d)]);
 const [U,V]=ends;const sumOther=frac(-F[1],F[0]);
 const gamLo=div(add(add(sumOther,neg(U[1])),neg(V[1])),frac(2n));
 const gamHi=div(add(add(sumOther,neg(U[0])),neg(V[0])),frac(2n));
 const products=U.flatMap(u=>V.map(v=>div(frac(F[4],F[0]),mul(u,v))));
 if(U.some(x=>!x[0])||V.some(x=>!x[0])||U[0][0]*U[1][0]<=0n||V[0][0]*V[1][0]<=0n)throw Error('root interval touches zero');
 const d2=add(products.reduce(min),neg(max(mul(gamLo,gamLo),mul(gamHi,gamHi))));
 const sep=add(V[0],neg(U[1])),coef=div(mul(mul(frac(abs(F[0])),sep),d2),frac(2n));
 const c=coef[0]/coef[1];if(c<1n)throw Error('complex pair lower bound');
 const lim=10n**BigInt(decimalPower),bits=2*lim.toString(2).length+32, seen=new Set,hits=[];
 function check(s,t){if(gcd(s,t)!==1n)return;const h=evalF(s,t);if(!wanted.has(String(h)))return;
  const id=s+'/'+t;if(seen.has(id))return;seen.add(id);
  const gx=at(G,s,t),den=B*h,zd=-6n*j*den;
  let actual=null,curvePoint=null;if(gx%den===0n){const X=gx/den,Ea=-36n*j*j,Eb=216n*j**3n*(210768n-2n*j**3n+2n*j),D=X**3n+Ea*X+Eb;if(D>=0n){let y=1n<<BigInt(Math.ceil(D.toString(2).length/2));if(D===0n)y=0n;else for(;;){const a=(y+D/y)/2n;if(a>=y)break;y=a;}if(y*y===D){curvePoint=[String(X),String(y)];if(gx%zd===0n&&y%(36n*j*j)===0n){const z=gx/zd,d=y/(36n*j*j);if(z%2n!==0n&&(j+d)%2n!==0n){const a=(j+d-1n)/2n,b=(j-d-1n)/2n,k=(z-1n)/2n;
  const P=x=>x*(x+1n)*(2n*x+1n)/6n;if(P(a)+P(b)+P(k)!==8782n)throw Error('source');actual=[a,b,k].map(String);}}}}}
  hits.push({s:String(s),t:String(t),h:String(h),curvePoint,actual});}
 check(1n,0n);let q0=1n;while(c*q0*q0<=2n*maxH)q0++;
 const Z=2n+(F.slice(1).map(abs).reduce((a,b)=>a>b?a:b)+maxH)/abs(F[0]);
 for(let t=1n;t<q0;t++)for(let s=-Z*t;s<=Z*t;s++)check(s,t);
 // Run both endpoints' simple continued fractions in lockstep. Any disagreement
 // before the first convergent beyond the requested denominator is a hard error.
 const counts=[];for(const iv of fixed){const {l,d}=refine(iv,bits);let n0=l,d0=d,n1=l+1n,d1=d;
  let oldP=0n,P=1n,oldQ=1n,Q=0n,count=0;
  for(;;){if(!d0||!d1)throw Error('insufficient precision');
   const floor=(n,d)=>n/d-(n%d<0n?1n:0n);
   const k=floor(n0,d0);if(k!==floor(n1,d1))throw Error('increase root precision');
   [n0,d0]=[d0,n0-k*d0];[n1,d1]=[d1,n1-k*d1];
   [oldP,P]=[P,k*P+oldP];[oldQ,Q]=[Q,k*Q+oldQ];
   if(Q>lim)break;if(Q>=q0)check(P,Q);count++;
  }counts.push(count);}
 return{j:row.j,decimalPower,c:String(c),firstDenominatorByLegendre:String(q0),counts,hits};
}

const args=process.argv.slice(2), allSmall=args.includes('--small-covers');
const power=Number(args.find(a=>a!=='--small-covers')??1000);
if(!Number.isSafeInteger(power)||power<1)throw Error('decimal power must be a positive integer');
const file=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const output=[];
if(allSmall){
 const models=file('../small-two-covers/forms.json');
 const reports=file('../small-two-covers/fixed-rhs-report.json');
 for(const row of reports.filter(r=>r.retained.length)){
   const model=models.find(r=>r.j===row.j&&r.id===row.id);
   if(!model)throw Error('missing reduced model');
   output.push({...continuedQuartic(model,row.retained,power),id:model.id});
 }
}else{
 const input=file('./rhs-data.json');
 for(const row of input){
   if(!targets.has(row.j))continue;
   const {G,B}=verifyCovariants(8782,row.j,row.F);
   output.push(continuedQuartic({...row,G,B},targets.get(row.j),power));
 }
 if(output.length!==targets.size)throw Error('missing input');
}
console.log(JSON.stringify(output,null,2));
