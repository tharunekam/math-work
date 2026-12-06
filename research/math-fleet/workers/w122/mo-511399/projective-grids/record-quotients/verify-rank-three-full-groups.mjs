import {deepStrictEqual} from 'node:assert';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {records,secondSaturation} from './verify-record-isogeny-descent.mjs';
import {prove} from './verify-rank-three-subgroup-all-heights.mjs';
function check(b,msg){if(!b)throw Error(msg);}
function abs(n){return n<0n?-n:n;}
function ceil(n,d){return (n+d-1n)/d;}
function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}
function dot(r,s){return r.reduce((v,n,i)=>v+n*s[i],0n);}

function gcd(a,b){a=abs(a);b=abs(b);while(b){const v=a%b;a=b;b=v;}return a;}
function rat(n,d=1n){check(d!==0n,'zero denominator');if(d<0n){n=-n;d=-d;}const h=gcd(n,d);return[n/h,d/h];}
function primeCheck(n){if(n<2n)return false;for(let v=2n;v*v<=n;v++)if(n%v===0n)return false;return true;}
function modPow(a,b,p){a=(a%p+p)%p;let r=1n;while(b){if(b&1n)r=r*a%p;a=a*a%p;b>>=1n;}return r;}
function vp(a,p){if(!a)throw Error('zero valuation');let v=0;while(a%p===0n){v++;a/=p;}return [v,a];}
function localClass(a,p){const [v,m]=vp(a,p);if(p===2n){const r=Number((m%8n+8n)%8n);return 4*(v%2)+({1:0,3:3,5:2,7:1})[r];}return 2*(v%2)+(modPow(m,(p-1n)/2n,p)===1n?0:1);}
function imageAt(roots,p){
 const bits=p===2n?3:2,dim=bits,goal=1<<dim,space=[0],wits=[],cmp=a=>localClass(a,p);
 function add(a,b,x){const v=a+(b<<bits);if(space.includes(v))return;space.push(...space.map(z=>z^v));wits.push(x);}
 for(let i=0;i<3;i++){const values=roots.map((v,j)=>i===j?(roots[i]-roots[(i+1)%3])*(roots[i]-roots[(i+2)%3]):roots[i]-v);add(cmp(values[0]),cmp(values[1]),'T'+i);}
 const depth=Math.max(...[roots[1]-roots[0],roots[2]-roots[0],roots[2]-roots[1]].map(t=>vp(t,p)[0]))+5;
 for(let d=-2;d<=depth&&space.length<goal;d++){const den=d<0?p**BigInt(-d):1n,pow=d>0?p**BigInt(d):1n,base=cmp(den);
  for(let u=1;u<=150&&space.length<goal;u++)for(const s of [1n,-1n])for(const v of roots){
    const n=v*den+BigInt(u)*s*pow,offs=roots.map(r=>n-r*den);if(offs.includes(0n))continue;
    const abc=offs.map(c=>cmp(c)^base);if(!(abc[0]^abc[1]^abc[2]))add(abc[0],abc[1],[String(n),String(den)]);
  }}
 if(space.length!==goal)throw Error('partial local image '+p+' '+space.length);
 return {space,wits,bits};
}
function modTwoRank(eq){const piv=new Map();for(let a of eq){while(a){const bit=a&-a;if(!piv.has(bit)){piv.set(bit,a);break;}a^=piv.get(bit);}}return piv.size;}
function rank34(field,primeList,diagnostic=false){
 const r=field.roots.map(BigInt),roots=r.map(t=>t-r[0]),[zero,p,q]=roots,pr=primeList.map(BigInt);
 let delta=2n*p*q*(q-p);for(const v of pr){if(!primeCheck(v)||delta%v)throw Error('bad prime input');while(delta%v===0n)delta/=v;}
 if(delta!==1n)throw Error('bad-prime factorization');
 const base=[-1n,...pr],n=base.length,eq=[1n],rows=[];
 const parity=x=>{let b=0;while(x){b^=1;x&=x-1;}return b;};
 for(const v of pr){const {space,wits,bits}=imageAt(roots,v),chars=base.map(a=>localClass(a,v)),images=[...chars,...chars.map(a=>a<<bits)];
  for(let t=1;t<1<<(2*bits);t++)if(space.every(x=>!parity(x&t))){let m=0n;images.forEach((x,j)=>{if(parity(x&t))m|=1n<<BigInt(j);});eq.push(m);}
  rows.push({prime:String(v),witnesses:wits});}
 if(diagnostic)return {eq,base,n};
 const rank=2*n-modTwoRank(eq)-2;if(rank<3)throw Error('known rank lower bound');
 return {roots:r.map(String),rankUpper:rank,locals:rows};
}
function checkPairClasses(model,pr,index){
 const {eq,base,n}=rank34(model,pr,true),classes=index===4?[[1,10,10],[1,55,55]]:index===10?[[13,1,13],[10256424649,10256424649,1]]:[[26,1,26],[949153,949153,1]];
 const squareMask=y=>{let x=BigInt(y),m=0n;for(let k=1;k<base.length;k++){let b=0;while(x%base[k]===0n){x/=base[k];b^=1;}if(b)m|=1n<<BigInt(k);}check(isqrt(x)**2n===x,'global class support');return m;};
 for(const d of classes){const [a,b,c]=d.map(squareMask);check((a^b)===c,'product square');const mask=a|(b<<BigInt(n));
  for(const w of eq){let v=mask&w,bit=0;while(v){bit^=1;v&=v-1n;}check(!bit,'Selmer class membership');}}
}
function positiveMod(a,p){return (a%p+p)%p;}
function sqrtFp(a,p){a=positiveMod(a,p);if(p===2n)return a;if(!a)return 0n;if(modPow(a,(p-1n)/2n,p)!==1n)throw Error('non-residue');if(p%4n===3n)return modPow(a,(p+1n)/4n,p);
 let d=p-1n,s=0;while(!(d%2n)){d/=2n;s++;}let n=2n;while(modPow(n,(p-1n)/2n,p)===1n)n++;let c=modPow(n,d,p),x=modPow(a,(d+1n)/2n,p),u=modPow(a,d,p);while(u!==1n){let v=u,j=0;while(v!==1n){j++;v=v*v%p;}const b=modPow(c,1n<<BigInt(s-j-1),p);x=x*b%p;c=b*b%p;u=u*c%p;s=j;}return x;
}
function sqrtLocal(a,p,R){const [v,u]=vp(a,p);check(v%2===0,'square valuation');if(v>=2*R)return 0n;let x,m;
 if(p===2n){check(positiveMod(u,8n)===1n,'dyadic square');x=1n;m=8n;for(let i=3;i<R;i++,m*=2n)if(positiveMod(x*x-u,2n*m)!==0n)x+=m/2n;}
 else{x=sqrtFp(u,p);const inv=modPow(2n*x,p-2n,p);m=p;for(let i=1;i<R;i++,m*=p){const z=(u-x*x)/m;x+=m*positiveMod(z*inv,p);}}
 const w=x*p**BigInt(v/2),mod=p**BigInt(R);check(positiveMod(w*w-a,mod)===0n,'sqrt lift');return w%mod;
}
function hilbert(a,b,p){const [av,u]=vp(a,p),[bv,v]=vp(b,p);if(p===2n){let f=positiveMod(u,8n),g=positiveMod(v,8n);return Number((((f-1n)*(g-1n)/4n)+BigInt(av)*(g*g-1n)/8n+BigInt(bv)*(f*f-1n)/8n)%2n);}
 return Number((BigInt(av*bv)*(p-1n)/2n+BigInt(bv*(localClass(u,p)&1)+av*(localClass(v,p)&1)))%2n);}
function cassels(field,phi,idx){
 const rs=field.roots.map(BigInt),roots=rs.map(v=>v-rs[0]),[,p,q]=roots;
 const d=(idx===4?[1,10,10]:idx===10?[13,1,13]:[26,1,26]).map(BigInt),d1=idx===4?55n:idx===10?10256424649n:949153n;
 const A=3255235599n,B=726343856n,delta=d.reduce((a,b)=>a*b,1n);
 if(idx===4)check(A*A-10n*B*B===p&&isqrt(q)**2n===q,'tangent rational points');
 else check(isqrt(q-p)**2n===q-p,'known tangent');
 const forms=(u,t)=>idx===4?[u[0]-isqrt(q)*t,A*u[0]-10n*B*u[1]-p*t]:[u[1]-isqrt(q-p)*t,u[0]-u[2]];
 let sum=0;const places=[];
 for(const l of phi.map(BigInt)){
  const R=l===2n?96:35,mod=l**BigInt(R),goal=d.map(x=>localClass(x,l)),du=Math.max(...[p,q,q-p].map(v=>vp(v,l)[0]))+4;let got=[];
  search:for(let e=-2;e<=du;e++){let den=e<0?l**BigInt(-e):1n,k=e<0?1n:l**BigInt(e),cden=localClass(den,l);
   for(let a=1;a<=240;a++)for(const s of [1n,-1n])for(const r of roots){
    const n=r*den+BigInt(a)*s*k,off=roots.map(v=>n-v*den);if(off.some(v=>!v)||off.some((v,j)=>(localClass(v,l)^cden)!==goal[j]))continue;
    const t=delta*den,sq=off.map((v,j)=>v*delta*delta*den/d[j]),u=sq.map(v=>sqrtLocal(v,l,R));const seen=[];
    for(let m=0;m<8;m++){const z=forms(u.map((v,j)=>m>>j&1?-v:v),t).map(v=>positiveMod(v,mod));if(z.some(y=>!y||vp(y,l)[0]>R-5))continue;
     seen.push(hilbert(z[0],d1,l)^hilbert(z[1],d1,l));}
    if(!seen.length)continue;if(seen.some(x=>x!==seen[0]))throw Error('sign dependence at '+l);
    if(got.some(v=>v.bit!==seen[0]))throw Error('local point dependence');
    if(!got.some(v=>v.n===String(n)&&v.den===String(den)))got.push({n:String(n),den:String(den),bit:seen[0]});
    if(got.length===2)break search;
   }}
  check(got.length>0,'need local point '+l);sum^=got[0].bit;places.push({l:String(l),points:got});
 }
 return {sum,places};
}
function sharperIndex(field,hb,primes){const r=field.roots.map(BigInt),p=r[1]-r[0],q=r[2]-r[0],d=q-p,ps=primes.map(BigInt);
 check(gcd(p,q)===1n,'coprime root gaps');const bit=x=>BigInt(x.toString(2).length),ratioHi=bit((q+d-1n)/d)*693148n,qLo=(bit(q)-1n)*693147n;
 const deps=ps.map(l=>Math.max(...[p,q,d].map(x=>vp(x,l)[0]))),b=BigInt(deps[0]);
 let lower=0n,mult=0;
 for(const m of [2,4,8,16,32,64]){let rhs=3n*qLo-2n*ratioHi-2n*b*693148n;
  for(let i=1;i<ps.length;i++){const n=2n*BigInt(deps[i]),step=gcd(n,BigInt(m)),k=(n/2n)/step*step;
   rhs-=ceil(3n*k*(n-k)*bit(ps[i])*693148n,n);}
  const cur=rhs/(6n*BigInt(m*m));if(cur>lower){lower=cur;mult=m;}
 }if(!lower)throw Error('height minimum');
 const reg=hb.diag.map(v=>BigInt(v[1])).reduce((a,b)=>a*b,1n),bound=isqrt(4n*reg*1000000000n/(lower**3n));
 return {m:mult,minimumMillion:String(lower),indexBound:String(bound)};
}
function smallPrimes(n){const a=new Uint8Array(n+1),out=[];for(let p=2;p<=n;p++)if(!a[p]){out.push(p);for(let j=p*p;j<=n;j+=p)a[j]=1;}return out;}
function finiteCurve(p,q,t){
 const mod=x=>{x%=t;return x<0?x+t:x;},m=(x,y)=>mod(x*y),pow=(x,k)=>{let v=1;for(;k;k=Math.floor(k/2),x=m(x,x))if(k%2)v=m(v,x);return v;};
 function inv(a){let r=t,s=a,x=0,y=1;while(s){const q=Math.floor(r/s);[r,s]=[s,r-q*s];[x,y]=[y,x-q*y];}if(r!==1)throw Error('zero inverse');return mod(x);}
 const neg=P=>P&&[P[0],mod(-P[1])],key=P=>P?P[0]+','+P[1]:'O';
 function add(P,Q){if(!P||!Q)return P||Q;const [x,y]=P,[u,v]=Q;let s;if(x===u){if(mod(y+v)===0)return null;s=m(mod(3*m(x,x)-2*m(p+q,x)+m(p,q)),inv(mod(y+y)));}else s=m(mod(v-y),inv(mod(u-x)));
  const z=mod(m(s,s)+p+q-x-u);return[z,mod(m(s,mod(x-z))-y)];}
 const mul=(k,P)=>{if(k<0){P=neg(P);k=-k;}let Q=null;for(;k;k=Math.floor(k/2),P=add(P,P))if(k%2)Q=add(Q,P);return Q;};
 function sqrt(a){if(!a)return 0;if(pow(a,(t-1)/2)!==1)return -1;if(t%4===3)return pow(a,(t+1)/4);let s=0,d=t-1;while(!(d%2)){d/=2;s++;}let n=2;while(pow(n,(t-1)/2)===1)n++;let c=pow(n,d),x=pow(a,(d+1)/2),u=pow(a,d);while(u!==1){let v=u,j=0;while(v!==1){j++;v=m(v,v);}const b=pow(c,2**(s-j-1));x=m(x,b);c=m(b,b);u=m(u,c);s=j;}return x;}
 function exactOrder(){let lo=Math.ceil((t+1-2*Math.sqrt(t))/16),hi=Math.floor((t+1+2*Math.sqrt(t))/16);if(lo===hi)return 16*lo;const w=Math.ceil(Math.sqrt(hi-lo+1)),ff=x=>m(m(x,x-p),x-q);let can=[];
  for(let x=1;x<150;x++){const y=sqrt(ff(x));if(y<=0)continue;const R=mul(16,[x,y]);if(!R)continue;
   if(!can.length){const tbl=new Map();let A=null;for(let k=0;k<w;k++,A=add(A,R)){const id=key(A);if(!tbl.has(id))tbl.set(id,[]);tbl.get(id).push(k);}
    let B=mul(-lo,R),step=mul(-w,R);for(let j=0;lo+j*w<=hi;j++,B=add(B,step))for(const k of tbl.get(key(B))||[])if(lo+j*w+k<=hi)can.push(lo+j*w+k);
   }else can=can.filter(n=>!mul(n,R));if(can.length===1)return 16*can[0];}
  return 0;
 }
 const red=G=>{const [X,Y,Z]=G.map(x=>Number((x%BigInt(t)+BigInt(t))%BigInt(t)));if(!Z)return null;const u=inv(Z);return [m(X,m(u,u)),m(Y,m(u,m(u,u)))];};
 return {mod,m,add,neg,mul,key,exactOrder,red,p,q,sqrt};
}
function reduceRows(basis,row,l){const m=x=>(x%l+l)%l;let r=row.slice();for(const [p,s]of basis){const a=r[p];if(a)r=r.map((v,j)=>m(v-a*s[j]));}
 let j=r.findIndex(x=>x);if(j<0)return false;let inv=1;while(m(inv*r[j])!==1)inv++;r=r.map(x=>m(x*inv));basis.push([j,r]);return true;
}
function proofRows(E,gens,l,N){const D=gens.map(P=>E.mul(N/l,P)),a=D.find(Boolean);if(!a)return [];const tab=new Map();let P=null;for(let j=0;j<l;j++,P=E.add(P,a))tab.set(E.key(P),j);
 if(P||tab.size!==l)throw Error('wrong group order');const b=D.find(p=>!tab.has(E.key(p))),x=[],y=[];for(const g of D){let h=g;
  for(let j=0;j<l;j++){const a=tab.get(E.key(h));if(a!==undefined){x.push(a);y.push(j);break;}h=E.add(h,E.neg(b));}
 }if(x.length!==3)throw Error('torsion coordinates');return b?[x,y]:[x];
}
function saturation(field,bound,primeLimit){
 const rs=field.roots.map(BigInt),p=rs[1]-rs[0],q=rs[2]-rs[0],delta=2n*p*q*(q-p);
 const gen=field.gs.map(P=>P.map(BigInt)).map(([x,y,z])=>[x-rs[0]*z*z,y,z]);
 const primes=smallPrimes(Math.max(primeLimit,bound)),basis=new Map(),proof=new Map();
 for(const l of primes.filter(l=>l>2&&l<=bound)){basis.set(l,[]);proof.set(l,[]);}
 const listed=new Set(basis.keys()),factorPrimes=smallPrimes(2+Math.ceil(Math.sqrt(primeLimit+2*Math.sqrt(primeLimit)+50)));let remaining=basis.size,last=0;
 for(const t of primes){if(!remaining||t>primeLimit)break;last=t;if(!(delta%BigInt(t)))continue;
  if(remaining<=150){const min=Math.ceil((t+1-2*Math.sqrt(t))/16),max=Math.floor((t+1+2*Math.sqrt(t))/16);if(![...listed].some(l=>basis.get(l).length<3&&Math.floor(max/l)>Math.floor((min-1)/l)))continue;}
  const E=finiteCurve(Number(p%BigInt(t)),Number(q%BigInt(t)),t),N=E.exactOrder();if(!N)continue;
  let z=N;const divisors=[];for(const w of factorPrimes){if(w*w>z)break;if(z%w)continue;divisors.push(w);while(z%w===0)z/=w;}if(z>1)divisors.push(z);for(const l of divisors){if(!listed.has(l)||l===t)continue;const B=basis.get(l);if(B.length===3)continue;const D=gen.map(E.red),rows=proofRows(E,D,l,N);let gain=false;
    for(const r of rows)if(reduceRows(B,r,l))gain=true;if(gain)proof.get(l).push([t,N,rows]);if(B.length===3)remaining--;}
 }
 return {bound,primeLimit,last,missing:[...basis].filter(([l,B])=>B.length<3).map(([l,b])=>[l,b.length]),proof:[...proof]};
}
function independentOrder(E,t,N){
 if((N-t-1)**2>4*t||N%16)return false;let mult=16,remain=N;const ds=[];
 for(let j=2;j*j<=remain;j++){if(remain%j===0){ds.push(j);while(remain%j===0)remain/=j;}}if(remain>1)ds.push(remain);
 const gg=(a,b)=>{while(b){const k=a%b;a=b;b=k;}return a;};
 const unique=()=>((N-mult-t-1)<0&&(N-mult-t-1)**2>4*t)&&((N+mult-t-1)>0&&(N+mult-t-1)**2>4*t);
 if(unique())return true;
 for(let x=1;x<160;x++){const y=E.sqrt(E.m(E.m(x,x-E.p),x-E.q));if(y<=0)continue;
  const P=[x,y];if(E.mul(N,P))return false;let d=N;for(const v of ds)while(d%v===0&&!E.mul(d/v,P))d/=v;
  mult=mult/gg(mult,d)*d;if(unique())return true;
 }
 return false;
}
function verifySaturation(field,row){
 const rr=field.roots.map(BigInt),p=rr[1]-rr[0],q=rr[2]-rr[0],gen=field.gs.map(P=>P.map(BigInt)).map(([x,y,z])=>[x-rr[0]*z*z,y,z]);
 const primes=smallPrimes(row.bound).filter(p=>p!==2),assert=x=>{if(!x)throw Error('saturation certificate');};
 const cache=new Map(),proof=new Map(row.proof);
 for(const l of primes){const used=proof.get(l)||[],H=[];
  for(const [t,N,expected] of used){assert((N-t-1)**2<=4*t&&N%16===0&&N%l===0&&t!==l);
   let E=cache.get(t);if(!E){E=finiteCurve(Number(p%BigInt(t)),Number(q%BigInt(t)),t);
    assert(independentOrder(E,t,N));cache.set(t,E);}
   const rows=proofRows(E,gen.map(E.red),l,N);
   assert(JSON.stringify(rows)===JSON.stringify(expected));for(const r of rows)reduceRows(H,r,l);
  }
  assert(H.length===3);
 }
 return {primes:primes.length,witnessFields:cache.size};
}
const expected=JSON.parse(readFileSync(new URL('./rank-three-full-groups.json',import.meta.url),'utf8'));
const selected=process.argv[3];
if(selected===undefined){
 for(let i=0;i<expected.length;i++){
  const child=spawnSync(process.execPath,['--max-old-space-size=48','--max-semi-space-size=2',process.argv[1],process.argv[2]??'',String(i)],{stdio:'inherit'});
  if(child.error)throw child.error;
  if(child.status!==0)throw Error('Source '+i+' exited '+child.status+' '+(child.signal??''));
 }
 process.exit(0);
}
check(/^(0|[1-9][0-9]*)$/.test(selected)&&Number(selected)<expected.length,'source index');
const original=(await records(process.argv[2]||undefined)).slice(113);
const images=JSON.parse(readFileSync(new URL('./record-isogeny-descent.json',import.meta.url),'utf8')).second;
for(const i of [Number(selected)]){
 const field=original[i],pr=expected[i].primes,sel=rank34(field,pr);
 let alternate=null,pairing=null;
 if(i===6){alternate=rank34(images[i][0],pr);check(alternate.rankUpper===3,'isogenous rank');}
 if([4,10,30].includes(i)){checkPairClasses(field,pr,i);pairing=cassels(field,pr,i);check(pairing.sum===1,'Cassels pairing');}
 check(sel.rankUpper===3||alternate||pairing,'rank certificate');
 const two=secondSaturation(field);check(two.index===1,'2-saturation');
 const {gram}=prove(field,8),height=sharperIndex(field,gram,pr),b=Number(height.indexBound);
 const result=saturation(field,b,expected[i].sat.last);
 check(!result.missing.length,'odd saturation');
 const statistics=verifySaturation(field,result),sat={i,b,last:result.last,missing:result.missing,stats:statistics,digest:createHash('sha256').update(JSON.stringify(result.proof)).digest('hex')};
 deepStrictEqual({i,primes:pr,sel,alternate,pairing,height,sat},expected[i]);
 console.log('Verified full group '+(i+1)+' of '+original.length);
}
