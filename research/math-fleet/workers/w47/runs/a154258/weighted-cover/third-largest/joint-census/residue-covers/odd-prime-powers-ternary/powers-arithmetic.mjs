function periodDivisor(index) {
 const t=BigInt(index);
 if(t%2n) return t%3n===0n ? 2n : 1n;
 const n=t/2n;
 let a=0n,b=1n;
 for(const bit of n.toString(2)){
  const c=a*(2n*b-a);
  const d=a*a+b*b;
  if(bit==='1'){a=d;b=c+d;}else{a=c;b=d;}
 }
 return n%2n===0n ? a : 2n*b-a;
}
function uniformMixedSharp(Q=1100n,I=1500n) {
 const D=1n<<80n,ceil=(a,b)=>(a+b-1n)/b,lg=n=>BigInt(n.toString(2).length-1);
 function cubeCeil(n){let a=0n,b=1n;while(b**3n<n)b*=2n;while(a+1n<b){const m=(a+b)/2n;if(m**3n<n)a=m;else b=m;}return b;}
 const rows=[];let total=0n;
 for(const a of [1n,2n])for(let k=0;k<=64;k++){
  const H=a*Q*3n**BigInt(k),c=864n*a*a,e=k===0?(a===1n?H:H/2n):(a===1n?2n*H/3n:H/3n);
  const wa=k===0?1n:9n,wb=k===0?1n:4n;
  const cr=cubeCeil(c*H*H),floor=cr**3n===c*H*H?cr:cr-1n;
  const geom=ceil(D*wa*(10n+7n*e)*cr,wb*10n*lg(H-1n)*H*H);
  let excess=0n;for(let i=1n;i<=I;i++){const terms=[[24n,i]];if(a===2n)terms.push([48n*H,(2n*i-1n)*H-1n]);
   for(let [u,v] of terms){if(u>2n*v){u=2n;v=1n;}
    const linear=ceil(D*wa*u,wb*v*H),quartic=ceil(D*wa*27n*u**4n,wb*256n*c*v**4n);
     let bound=linear<quartic?linear:quartic;
     if(27n*u**3n*H>=64n*c*v**3n){
       const diff=u*H-v*floor;
       const point=diff>0n?ceil(D*wa*diff,wb*v*H*H):0n;
       if(point<bound)bound=point;
     }
     excess+=bound;
   }}
  const discarded=ceil(D*wa*2n*27n*49n**4n,wb*256n*c*3n*I**3n);
  const charge=geom+excess+discarded;
  rows.push({a:String(a),k,H:String(H),geom:String(geom),excess:String(excess),discarded:String(discarded),charge:String(charge)});total+=charge;
 }
 const remainder=ceil(D*4000n,3n**21n);total+=remainder;
 return {Q:String(Q),I:String(I),denominator:String(D),rows,remainder:String(remainder),numerator:String(total)};
}
function tailPower(q,e){
 const D=1n<<80n;function floor(n){let a=0n,b=1n;while(b**3n<=n)b*=2n;while(a+1n<b){let m=(a+b)/2n;if(m**3n<=n)a=m;else b=m;}return a;}
 const s=floor(q*100n**3n),x=floor(q**e*1000n**3n),num=D*36n*1000n*s,den=5n*x*(s-100n);
 if(q**e<2n**24n)throw Error('tail out of range');return (num+den-1n)/den;
}
function exactMixedLow(q,records,core,limit=3500,window=240,exponent=1) {
const unit=1n<<80n, reg=30774088320338620953867n, up=(a,b)=>(a+b-1n)/b,gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a;},rt=n=>{let a=0n,b=1n;while(b**3n<=n)b*=2n;while(a+1n<b){let m=(a+b)/2n;if(m**3n<=n)a=m;else b=m;}return a;};
const index=Object.fromEntries(records.map(r=>[r.a+'-'+r.k,r])),parts=[],periodCache=new Map;
function allPeriod(T){if(!periodCache.has(T))periodCache.set(T,periodDivisor(T));return periodCache.get(T);}
function primitiveT(T){let R=allPeriod(T);for(const p of [2,3,q])if(T%p===0){let g=allPeriod(T/p),x;while((x=gcd(R,g))>1n)R/=x;}return R;}
function isPrimeSmall(p){if(p>4e9)throw Error('explicit primality range');if(p<2)return false;for(let l=2;l*l<=p;l++)if(p%l===0)return false;return true;}
function quota(R,L){let n=0n,x=L+1n;while(x<=R){n++;x*=L+1n;}return n;}
function masks(p,t,d){const shapes=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]];const F=[0n,1n];for(let i=2;i<6*d;i++)F.push((F.at(-1)+F.at(-2))%p);return shapes.map(shape=>{const freq=new Map;let mx=0;for(let sheet=0;sheet<4;sheet++)for(const [a,b] of shape){const s=(a+3*(sheet>>1))%6,t=(b+3*(sheet&1))%6;const A=new Map,B=new Map;for(let i=0;i<d;i++){const x=F[s+6*i],y=F[t+6*i]**2n%p;A.set(x,(A.get(x)??0)+1);B.set(y,(B.get(y)??0)+1);}for(const [x,n] of A)for(const [y,m] of B){const z=(x+y)%p,v=(freq.get(z)??0)+n*m;freq.set(z,v);if(v>mx)mx=v;}}return mx;});}
for(const a of [1,2])for(let k=0;k<=64;k++){const h=BigInt(a)*BigInt(q)**BigInt(exponent)*3n**BigInt(k),e=k===0?(a===1?h:h/2n):(a===1?2n*h/3n:h/3n),cg=rt(864n*BigInt(a*a)*h*h),wa=k?9n:1n,wb=k?4n:1n,r=index[a+'-'+k];const load=p=>{const z=48n*h*h/p,m=z>cg?z:cg;return m<2n*h?m:2n*h;};let charges=[0n,0n],old=0n,R=null,nFinal=null,recognized=[],usedTables=[];
if(r){const L=BigInt(r.bound),n=(10n+7n*e)/(10n*BigInt(L.toString(2).length-1)),generic=up(unit*wa*load(L),wb*h*h);
  old=n===0n?0n:up(unit*wa*n*load(L),wb*h*h);for(const key of r.candidates)old+=up(unit*wa*load(BigInt(key)),wb*h*h);
  if(h<=BigInt(limit)){
   const T=Number(2n*h),d=Number(h)/(k?3:1);R=primitiveT(T);
   for(const x of r.candidates){const p=BigInt(x);if(isPrimeSmall(Number(p))){if(R%p)throw Error('missing prime');recognized.push(p);while(R%p===0n)R/=p;}}
   if(R>1n && R<(L+1n)**2n){recognized.push(R);R=1n;}
   const n2=quota(R,L);nFinal=String(n2);const unknown=up(unit*wa*n2*load(L),wb*h*h);charges=[unknown,unknown];
   for(const p of recognized){if(d<=window){const v=masks(p,T,d);usedTables.push([String(p),...v]);for(let side=0;side<2;side++)charges[side]+=up(unit*BigInt(v[side]),16n*BigInt(d*d));}
    else{const c=up(unit*wa*load(p),wb*h*h);charges[0]+=c;charges[1]+=c;}}
   charges=charges.map(x=>x<old?x:old);
  }else charges=[old,old];
 } else {if(k===0)throw Error('missing base');const n=(10n+7n*e)/(10n*BigInt((h-1n).toString(2).length-1)),H=10n+7n*BigInt(n.toString(2).length);
  old=up(unit*wa*n*cg,wb*h*h)+up(unit*wa*48n*(3n*h-1n)*H,wb*2n*h*(h-1n)*10n);charges=[old,old];}
 parts.push({a,k,charge:charges.map(String),old:String(old),remaining:R===null?null:String(R),quota:nFinal,recognized:recognized.map(String),exact_masks:usedTables});}
function bound(c,from){const charges=[0,1].map(b=>parts.filter(s=>s.k>=from).reduce((n,s)=>n+BigInt(s.charge[b]),up(4000n*unit,3n**21n)));
 const f=c.parities.map((p,b)=>({num:String(BigInt(p.base)*unit-BigInt(p.total)*(charges[b]+reg)),den:String(BigInt(p.total)*unit)}));
 return {from,charges:charges.map(String),fractions:f,minimum:Math.min(...f.map(z=>Number(z.num)/Number(z.den)))};}
const g=bound(core[1],0),s=core[q]?bound(core[q],core[q].J+2):g;return {q,limit,window,parts,result:g.minimum>=s.minimum?g:s};}
function certifyHints(cert){
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function pow(a,n,m){let z=1n;while(n){if(n%2n)z=z*a%m;n/=2n;if(n)a=a*a%m;}return z;}
 const seen=new Set();
 function proven(s){s=String(s);if(seen.has(s))return true;const n=BigInt(s);if(n<1000000n){if(n<2n)return false;for(let j=2n;j*j<=n;j++)if(n%j===0n)return false;seen.add(s);return true;}
 const row=cert[s];if(!row)return false;let f=1n;const primes=new Set();
 for(const [t,e,a] of row){const r=BigInt(t),w=BigInt(a);if(primes.has(t)||r>=n||e<1||!Number.isSafeInteger(e)||!proven(t))throw Error('bad recursive prime');primes.add(t);f*=r**BigInt(e);if((n-1n)%f||pow(w,n-1n,n)!==1n||gcd((pow(w,(n-1n)/r,n)+n-1n)%n,n)!==1n)throw Error('bad Pocklington '+n);}
 if(f*f<=n)throw Error('insufficient Pocklington '+n);seen.add(s);return true;}
 for(const s of Object.keys(cert))if(!proven(s))throw Error('invalid');return proven;
}
function factorGroups(q,m,records,hints,proven,window=210){
 const D=1n<<80n,up=(a,b)=>(a+b-1n)/b,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 function root(n,e){let l=0n,h=1n;while(h**e<=n)h*=2n;while(l+1n<h){const t=(l+h)/2n;if(t**e<=n)l=t;else h=t;}return l;}
 function masks(p,t,d){const shapes=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]];const F=[0n,1n];for(let i=2;i<6*d;i++)F.push((F.at(-1)+F.at(-2))%p);return shapes.map(shape=>{const freq=new Map;let mx=0;for(let sheet=0;sheet<4;sheet++)for(const [a,b] of shape){const s=(a+3*(sheet>>1))%6,t=(b+3*(sheet&1))%6;const A=new Map,B=new Map;for(let i=0;i<d;i++){const x=F[s+6*i],y=F[t+6*i]**2n%p;A.set(x,(A.get(x)??0)+1);B.set(y,(B.get(y)??0)+1);}for(const [x,n] of A)for(const [y,m] of B){const z=(x+y)%p,v=(freq.get(z)??0)+n*m;freq.set(z,v);if(v>mx)mx=v;}}return mx;});}

 const out=[];
 for(const r of records){const a=r.a,k=r.k,h=BigInt(r.h),T=2n*h,entries=hints[String(T)];if(!entries)continue;
  let R=periodDivisor(T);for(const p of [2n,3n,BigInt(q)])if(T%p===0n){const d=periodDivisor(T/p);let g;while((g=gcd(R,d))>1n)R/=g;}
  const L=BigInt(r.bound),c=root(864n*BigInt(a*a)*h*h,3n),wa=k?9n:1n,wb=k?4n:1n;
  const load=p=>{let z=48n*h*h/p;z=c>z?c:z;return z<2n*h?z:2n*h;},real=new Set;
  for(const s of r.candidates){const p=BigInt(s);if(p>1000000000n)throw Error('direct primality input');let prime=true;for(let j=2n;j*j<=p;j++)if(p%j===0n){prime=false;break;}if(prime){if(R%p)throw Error('period');while(R%p===0n)R/=p;real.add(p);}}
  for(const s of entries){const p=BigInt(s);if(p>1n&&R%p===0n&&proven(s)){while(R%p===0n)R/=p;real.add(p);}}
  const blocks=[];for(const s of entries){const g=gcd(R,BigInt(s));if(g>1n){blocks.push(g);R/=g;}}if(R>1n)blocks.push(R);
  let budget=0n;const unknown=[];
  for(const u of blocks){let n=0n,v=1n;while(v*(L+1n)<=u){n++;v*=L+1n;}if(n===0n)throw Error('cutoff broken');if(n===1n){real.add(u);continue;}
   const high=root(u,n),w=(n-1n)*load(L)+load(high<L?L:high);budget+=up(D*wa*w,wb*h*h);unknown.push([String(u),Number(n)]);}
  const d=Number(h)/(k?3:1),ch=[budget,budget],exact=[];for(const p of real){if(d<=window){const v=masks(p,Number(T),d);exact.push([String(p),...v]);for(const side of [0,1])ch[side]+=up(D*BigInt(v[side]),16n*BigInt(d*d));}else{const lev=up(D*wa*load(p),wb*h*h);ch[0]+=lev;ch[1]+=lev;}}
  out.push({m,a,k,T:String(T),explicit:[...real].map(String),unknown,exact,charge:ch.map(String)});
 }
 return out;
}
function combinePowers(q,linear,powers,old,exact,cores,oldProofs,extra=new Map()) {
 const D=1n<<80n,reg=30774088320338620953867n,up=(a,b)=>(a+b-1n)/b,sm=(a,b)=>a<b?a:b,valid=(f,g)=>BigInt(f.num)*BigInt(g.den)>=BigInt(g.num)*BigInt(f.den),ratio=(n,d)=>({num:String(n),den:String(d)});
 const qs=BigInt(q),rows=[],charges=[0n,0n],linearM=exact.find(v=>v.m===1),previous=[...old.fractions],upgrade=[];
 let e=1;
 for(;qs**BigInt(e)<2n**42n;e++){
  const base=qs**BigInt(e), generic=uniformMixedSharp(base,400n), b=generic.rows.map(r=>[BigInt(r.charge),BigInt(r.charge)]),list=e===1?linear:powers.filter(z=>z.m===e),prev=exact.find(v=>v.m===e);
  for(const [i,r] of generic.rows.entries()){
    const a=Number(r.a),k=r.k,h=BigInt(r.H),key=e+'/'+a+'/'+k;
    for(const parts of [...(prev?[prev.parts]:[]),...(e===1?oldProofs.map(s=>s.parts):[])]){
      const x=parts.find(v=>v.a===a&&v.k===k);
      if(x)for(const side of [0,1])b[i][side]=sm(b[i][side],BigInt(x.charge[side]));
    }
    if(extra.has(key)){const v=extra.get(key);for(const side of [0,1])b[i][side]=sm(b[i][side],BigInt(v[side]));}
  }
  const total=(side,begin)=>b.reduce((n,v,i)=>generic.rows[i].k>=begin?n+v[side]:n,BigInt(generic.remainder));
  if(e===1){
    for(const c of [cores[1],...(cores[q]?[cores[q]]:[])]){
      const from=c===cores[1]?0:c.J+2;
      for(const side of [0,1]){
        const p=c.parities[side],base=BigInt(p.base),t=BigInt(p.total),f=ratio(base*D-t*(reg+total(side,from)),t*D);
        if(valid(f,previous[side]))previous[side]=f;
      }
    }
  }else {
    for(const side of [0,1])charges[side]+=total(side,0);
  }
  rows.push([e,...[0,1].map(side=>String(total(side,0)))]);
 }
 const tail=tailPower(qs,BigInt(e));for(const side of [0,1])charges[side]+=tail;
 return {q,e,rows,tail:String(tail),linear:previous,fractions:previous.map((p,side)=>ratio(BigInt(p.num)*D-BigInt(p.den)*charges[side],BigInt(p.den)*D))};
}
export {periodDivisor,uniformMixedSharp,tailPower,exactMixedLow,certifyHints,factorGroups,combinePowers};
