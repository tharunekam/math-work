function exactMixedLow(q,records,core,limit=3500,window=240) {
const unit=1n<<80n, reg=30774088320338620953867n, up=(a,b)=>(a+b-1n)/b,gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a;},rt=n=>{let a=0n,b=1n;while(b**3n<=n)b*=2n;while(a+1n<b){let m=(a+b)/2n;if(m**3n<=n)a=m;else b=m;}return a;};
const index=Object.fromEntries(records.map(r=>[r.a+'-'+r.k,r])),parts=[],periodCache=new Map;
function allPeriod(T){if(periodCache.has(T))return periodCache.get(T);let a=0n,b=1n;for(const w of T.toString(2)){const c=a*(2n*b-a),d=a*a+b*b;if(w==='1'){a=d;b=c+d}else{a=c;b=d;}}const z=gcd(a,b-1n);periodCache.set(T,z);return z;}
function primitiveT(T){let R=allPeriod(T);for(const p of [2,3,q])if(T%p===0){let g=allPeriod(T/p),x;while((x=gcd(R,g))>1n)R/=x;}return R;}
function isPrimeSmall(p){if(p>1e9)throw Error('explicit primality range');if(p<2)return false;for(let l=2;l*l<=p;l++)if(p%l===0)return false;return true;}
function quota(R,L){let n=0n,x=L+1n;while(x<=R){n++;x*=L+1n;}return n;}
function masks(p,t,d){const shapes=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]];const F=[0n,1n];for(let i=2;i<6*d;i++)F.push((F.at(-1)+F.at(-2))%p);return shapes.map(shape=>{const freq=new Map;let mx=0;for(let sheet=0;sheet<4;sheet++)for(const [a,b] of shape){const s=(a+3*(sheet>>1))%6,t=(b+3*(sheet&1))%6;const A=new Map,B=new Map;for(let i=0;i<d;i++){const x=F[s+6*i],y=F[t+6*i]**2n%p;A.set(x,(A.get(x)??0)+1);B.set(y,(B.get(y)??0)+1);}for(const [x,n] of A)for(const [y,m] of B){const z=(x+y)%p,v=(freq.get(z)??0)+n*m;freq.set(z,v);if(v>mx)mx=v;}}return mx;});}
for(const a of [1,2])for(let k=0;k<=64;k++){const h=BigInt(a*q)*3n**BigInt(k),e=k===0?(a===1?h:h/2n):(a===1?2n*h/3n:h/3n),cg=rt(864n*BigInt(a*a)*h*h),wa=k?9n:1n,wb=k?4n:1n,r=index[a+'-'+k];const load=p=>{const z=48n*h*h/p,m=z>cg?z:cg;return m<2n*h?m:2n*h;};let charges=[0n,0n],old=0n,R=null,nFinal=null,recognized=[],usedTables=[];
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
export {exactMixedLow};
