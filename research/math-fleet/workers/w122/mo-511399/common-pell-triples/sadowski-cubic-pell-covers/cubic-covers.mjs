import {factorEngine} from '../origin-catalog/origin-catalog.mjs';
function baseMath(){function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}function isqrt(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let b=(a+n/a)/2n;if(b>=a)return a;a=b;}}function pm(a,e,p){let v=1n;a=(a%p+p)%p;while(e){if(e%2n)v=v*a%p;a=a*a%p;e/=2n;}return v;}function mod(a,p){return(a%p+p)%p;}return {gcd,isqrt,pm,mod};}

const {gcd,isqrt,pm,mod}=baseMath();

function splitSelmer(P,Q,engine) {
 const p=BigInt(P),q=BigInt(Q),roots=[0n,p,q],places=new Set([2n]);
 const factor=engine.factor;
 for(const v of [p,q,q-p])for(const[k]of factor(v))places.add(k);
 const primes=[...places].sort((a,b)=>a<b?-1:1),units=[-1n,...primes],n=units.length,global=[],cert=[],tors=[[p*q,-p],[p,p*(p-q)],[q,q-p]];
 function mod(x,m){x%=m;return x<0n?x+m:x;}
 function pow(a,k,m){a=mod(a,m);let v=1n;while(k){if(k%2n)v=v*a%m;a=a*a%m;k/=2n;}return v;}
 function push(basis,m){let u=m;while(u){const j=u.toString(2).length-1;if(!basis[j]){basis[j]=u;return true;}u^=basis[j];}return false;}
 function count(b){return b.filter(x=>x!==undefined).length;}
 for(const l of [0n,...primes]){
  const dim=l===0n?1:l===2n?3:2,max=l===0n?1:l===2n?3:2,local=[],witness=[],cache=new Map;
  function sign(x){if(!x)throw Error('zero loc');if(l===0n)return x<0n?1:0;let t=0;while(x%l===0n){x/=l;t^=1;}if(l===2n){const r=Number(mod(x,8n));return t+2*([0,0,0,3,0,2,0,1][r]);}const u=mod(x,l);let s=cache.get(u);if(s===undefined){s=pow(u,(l-1n)/2n,l)===1n?0:2;cache.set(u,s);}return t+s;}
  function insert(u,v,mark){if(push(local,BigInt(sign(u)+(sign(v)<<dim))))witness.push(mark);}
  for(let i=0;i<tors.length;i++)insert(...tors[i],['T',i]);if(l!==0n&&count(local)<max){
   search:for(let dPow=0;dPow<=2;dPow++){const d=l**BigInt(dPow);for(let e=0;e<=28;e++){const z=l**BigInt(e);for(let center=0;center<3;center++)for(let t=1;t<=50;t++)for(const s of [-1n,1n]){const x=roots[center]*d*d+s*BigInt(t)*z,ns=roots.map(r=>x-r*d*d);if(ns.some(u=>!u))continue;if((sign(ns[0])^sign(ns[1])^sign(ns[2]))!==0)continue;insert(ns[0],ns[1],[String(x),String(d)]);if(count(local)===max)break search;}}}
  }if(count(local)!==max)throw Error('local image '+l);
  const maps=units.map(sign);const ls=local.filter(x=>x!==undefined).map(Number);
  function par(x){let d=0;while(x){x&=x-1;d^=1;}return d;}
  for(let w=1;w<(1<<(2*dim));w++){if(ls.some(v=>par(w&v)))continue;let row=0n;for(let j=0;j<n;j++){if(par(w&maps[j]))row|=1n<<BigInt(j);if(par(w&(maps[j]<<dim)))row|=1n<<BigInt(j+n);}push(global,row);}
  cert.push({p:String(l),witness});
 }
 return {p:String(p),q:String(q),support:primes.map(String),constraints:count(global),rankUpper:2*n-count(global)-2,global:global.filter(v=>v!==undefined).map(String),localWitnesses:cert};
}



function sixSeeds(){let out=[];for(let s of [[5n,1n],[17n,3n]])for(let j=0;j<3;j++){out.push(s.map(String));let a=23n*s[0]+132n*s[1],b=4n*s[0]+23n*s[1],g=gcd(a,b);s=[a/g,b/g];}return out;}

function cubicPolys(s){const [a,b]=s.map(BigInt),plus=(x,y,n=1n)=>Array.from({length:Math.max(x.length,y.length)},(_,i)=>(x[i]||0n)+n*(y[i]||0n)),sc=(x,n)=>x.map(v=>v*n),mul=(x,y)=>{let z=Array(x.length+y.length-1).fill(0n);for(let i=0;i<x.length;i++)for(let j=0;j<y.length;j++)z[i+j]+=x[i]*y[j];return z;},j=[0n,99n,0n,1n],k=[33n,0n,3n],B=plus(sc(k,a),sc(j,b)),A=plus(plus(sc(B,5n),sc(j,a)),sc(k,33n*b)),aa=mul(A,A),bb=mul(B,B),ab=mul(A,B),F=plus(plus(mul(aa,aa),mul(aa,bb),76n),mul(bb,bb),64n),G=plus(plus(sc(aa,5n),ab,-2n),bb,-40n),H=plus(plus(aa,ab,-4n),bb,-8n);
return {A,B,D:[-33n,0n,1n],M4:plus(A,B,-4n),P2:plus(A,B,2n),F,G,H,M6:plus(A,B,-6n),L4:plus(sc(A,3n),B,4n)};}

function cubicIrred(s){const h=cubicPolys(s),keys=['A','B','M4','P2','F','G','H','M6','L4'],base={A:[0,1],B:null,M4:[-4,1],P2:[2,1],F:[64,0,76,0,1],G:[-40,-2,5],H:[-8,-4,1],M6:[-6,1],L4:[4,3]},res={};for(let p=5;p<2000&&Object.keys(res).length<keys.length;p++){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(n=>p%n===0))continue;const mod=x=>(x%p+p)%p,A=h.A.map(x=>Number(x%BigInt(p))),B=h.B.map(x=>Number(x%BigInt(p))),ev=(a,x)=>a.reduceRight((v,c)=>mod(v*x+c),0),iv=Array(p).fill(0);iv[1]=1;for(let k=2;k<p;k++)iv[k]=mod(-Math.floor(p/k)*iv[p%k]);let seen=new Set,ok=true;for(let w=0;w<=p;w++){let a=w===p?A[3]:ev(A,w),b=w===p?B[3]:ev(B,w);if(!a&&!b){ok=false;break;}seen.add(b?mod(a*iv[mod(b)]):p);}if(!ok)continue;
for(const k of keys){if(res[k])continue;let phi=base[k];if(phi===null){if(!seen.has(p))res[k]=[p,p];continue;}for(let x=0;x<p;x++)if(ev(phi,x)===0&&ev(phi.slice(1).map((v,i)=>v*(i+1)),x)!==0&&!seen.has(x)){res[k]=[p,x];break;}}}
return res;}

function cubicData(s,irred,eng){const all=cubicPolys(s),keys=Object.keys(all),facs={},outs=[],enumD=a=>{let d=[1n];for(const[p,k]of eng.factor(a<0n?-a:a)){const m=d.slice();let x=1n;for(let j=0;j<k;j++){x*=p;d.push(...m.map(v=>v*x));}}return d;};for(const k of keys){let f=all[k],g=f.reduce(gcd);f=f.map(x=>x/g);if(f.at(-1)<0)f=f.map(x=>-x);let grp=[];if(k!=='D'&&!irred[k]){if(f.length!==4)throw Error('nonlinear exception');let rt=null;for(const a of enumD(f[0]))for(const b of enumD(f[3]))for(const v of[a,-a]){if(gcd(v,b)===1n&&f.reduce((z,x,i)=>z+x*v**BigInt(i)*b**BigInt(3-i),0n)===0n)rt=[v,b];}if(!rt)throw Error('rational root missing '+k);let [a,b]=rt,q=[0n,0n,0n];for(let j=2;j>=0;j--){q[j]=(f[j+1]+(q[j+1]||0n)*a)/b;}if(-a*q[0]!==f[0])throw Error('linear division');if(isqrt(q[1]**2n-4n*q[0]*q[2])**2n===q[1]**2n-4n*q[0]*q[2])throw Error('quadratic split');grp.push([k+'1',[-a,b]],[k+'2',q]);}else grp.push([k,f]);facs[k]=grp.map(v=>v[0]);outs.push(...grp);}
return {factors:outs.map(([k,f])=>[k,f.map(String)]),legs:[['D','M4','P2','F','A','B','G'],['D','M4','P2','F','H','M6','L4'],['D','A','B','G','H','M6','L4']].map(keys=>keys.flatMap(k=>facs[k]))};}

function checkCubicGusic(data,w){const [n,d]=w.map(BigInt),values=new Map([['sign',-1n],['two',2n],['three',3n]]);for(const[k,v]of data.factors){let f=v.map(BigInt);const z=f.reduce((x,b,i)=>x+b*n**BigInt(i)*d**BigInt(f.length-1-i),0n)*(f.length%2===0?d:1n);if(!z)return null;values.set(k,z);}const l=data.legs.map(keys=>['sign','two','three',...keys]),basis=l.map(()=>[]),witness=l.map(()=>[]);for(let p=5;p<1400;p+=2){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(k=>p%k===0))continue;const sq=new Set(Array.from({length:p},(_,i)=>i*i%p)),vp=new Map([...values].map(([k,x])=>[k,mod(x,BigInt(p))]));for(let j=0;j<3;j++){const v=l[j].map(k=>Number(vp.get(k)));if(v.some(x=>!x))continue;let z=v.reduce((n,x,i)=>n|(sq.has(x)?0:1<<i),0);for(let i=0;i<l[j].length&&z;i++)if(z>>i&1){if(basis[j][i])z^=basis[j][i];else{basis[j][i]=z;witness[j].push(p);break;}}}}
return {rank:witness.map(q=>q.length),needed:l.map(q=>q.length),ok:witness.every((q,j)=>q.length===l[j].length),witness};}

function cubicSpec(s,w,engine,selmer){const [a,b]=s.map(BigInt),[u,d]=w.map(BigInt),j=u*(u*u+99n*d*d),k=3n*d*(u*u+11n*d*d),zy=a*k+b*j,vn=5n*zy+a*j+33n*b*k,vd=zy;if(!vd)return null;let q=gcd(vn,vd),x=vn/q,z=vd/q;if(z<0n){x=-x;z=-z;}let D=8n*z*z+10n*x*z-x*x,F=x**4n+76n*x*x*z*z+64n*z**4n,G=5n*x*x-2n*x*z-40n*z*z,H=x*x-4n*x*z-8n*z*z,P=6n*D*(x-4n*z)*(x+2n*z)*F,Q=4n*z*D*x*G*G;if(!P||!Q||P===Q)return null;let raw=[0n,P,Q].sort((a,b)=>a<b?-1:1),p=raw[1]-raw[0],q2=raw[2]-raw[0],gg=gcd(p,q2),h=1n;for(const [l,v]of engine.factor(gg))h*=l**BigInt(Math.floor(v/2));p/=h*h;q2/=h*h;const v=selmer(p,q2,engine);return{s:s.map(String),w:w.map(String),parameter:[x,z].map(String),roots:[p,q2].map(String),rank:v.rankUpper,support:v.support};}

function cubicTwistSpec(s,w,engine,selmer){const [a,b]=s.map(BigInt),[u,d]=w.map(BigInt),j=u*(u*u+99n*d*d),k=3n*d*(u*u+11n*d*d),zy=a*k+b*j,vn=5n*zy+a*j+33n*b*k,vd=zy;if(!vd)return null;let q=gcd(vn,vd),x=vn/q,z=vd/q;if(z<0n){x=-x;z=-z;}let D=8n*z*z+10n*x*z-x*x,F=x**4n+76n*x*x*z*z+64n*z**4n,G=5n*x*x-2n*x*z-40n*z*z,H=x*x-4n*x*z-8n*z*z,P=6n*D*(x-4n*z)*(x+2n*z)*F,Q=4n*z*D*x*G*G;if(!P||!Q||P===Q)return null;const twist=u*u-33n*d*d;P*=twist;Q*=twist;let raw=[0n,P,Q].sort((a,b)=>a<b?-1:1),p=raw[1]-raw[0],q2=raw[2]-raw[0],gg=gcd(p,q2),h=1n;for(const [l,v]of engine.factor(gg))h*=l**BigInt(Math.floor(v/2));p/=h*h;q2/=h*h;const v=selmer(p,q2,engine);return{s:s.map(String),w:w.map(String),parameter:[x,z].map(String),roots:[p,q2].map(String),rank:v.rankUpper,support:v.support};}

function cubicFiberChecks(roots){const p0=BigInt(roots[0]),q0=BigInt(roots[1]),ells=[3,5,7,11,13,17,19,37,43,67,163],tested=[],ok=new Map;let gp=0n,el=[];for(let p=5;p<1000;p++){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(k=>p%k===0))continue;const a=Number(p0%BigInt(p)),b=Number(q0%BigInt(p));if(!a||!b||a===b)continue;const squares=new Set(Array.from({length:p},(_,j)=>j*j%p));let count=1;for(let x=0;x<p;x++){let n=((x*(x-a)%p*(x-b)%p)+p)%p;count+=n===0?1:squares.has(n)?2:0;}const tr=p+1-count;let collect=false;if(gp!==4n){let next=gcd(gp,BigInt(count));if(gp!==next){gp=next;collect=true;}}for(const l of ells){if(l===p||ok.has(l))continue;let disc=((tr*tr-4*p)%l+l)%l;if(Array.from({length:l},(_,i)=>i).every(x=>x*x%l!==disc)){ok.set(l,p);collect=true;}}if(collect)tested.push([p,count]);if(gp===4n&&ok.size===ells.length)break;}
 if(gp!==4n||ok.size<ells.length)throw Error('missing Frobenius');return{counts:tested,odd:ells.map(l=>[l,ok.get(l)])};}
function cubicIdentities(rec){const fs=new Map(rec.factorData.factors.map(([k,f])=>[k,f.map(BigInt)])),p=cubicPolys(rec.seed),span=rec.factorData.legs.flat(),kby={A:['A1','A2'],P2:['P21','P22'],L4:['L41','L42']};const ev=(f,x)=>f.reduceRight((a,b)=>a*x+b,0n);const [a,b]=rec.seed.map(BigInt);if(a*a-33n*b*b!==-8n)throw Error('Pell constant');
for(const [k,f]of Object.entries(p)){const co=f.reduce(gcd),sign=f.at(-1)<0n?-1n:1n;let u=co;for(const l of [2n,3n])while(u%l===0n)u/=l;if(u!==1n)throw Error('constant squareclass');const nums=fs.has(k)?[fs.get(k)]:kby[k].map(t=>fs.get(t));for(let i=0n;i<14n;i++)if(ev(f,i)!==sign*co*nums.reduce((z,v)=>z*ev(v,i),1n))throw Error('factor identity');}
for(let w=-12n;w<=12n;w++){const d=Object.fromEntries(Object.entries(p).map(([k,f])=>[k,ev(f,w)])),{A,B,D,M4,P2,F,G,H,M6,L4}=d,base=8n*B*B+10n*A*B-A*A;if(base!==8n*D**3n)throw Error('cubic pullback');const P=48n*D*M4*P2*F,Q=32n*D*A*B*G*G;if(Q-P!==128n*D**4n*H*M6*L4)throw Error('root gap');}return 25;}

export function certify(){
 const seeds=sixSeeds(),engine=factorEngine();
 const main=[[-3,2],[0,1],[2,1],[3,5],[0,1],[2,1]],twist=[[3,2],[0,1],[0,1],[4,3],[-2,1],[-2,3]];
 return seeds.map((s,i)=>{
  const irreducibility=cubicIrred(s),factorData=cubicData(s,irreducibility,engine);
  function one(isTwist){
   const data={...factorData,legs:factorData.legs.map((leg,j)=>isTwist&&j===0?leg.filter(k=>k!=='D'):leg)},parameter=(isTwist?twist:main)[i];
   const rank=(isTwist?cubicTwistSpec:cubicSpec)(s,parameter,engine,splitSelmer),injection=checkCubicGusic(data,parameter),frobenius=cubicFiberChecks(rank.roots);
   if(!injection?.ok||rank.rank!==(isTwist?0:3))throw Error('specialization bound');
   return {rank,injection,frobenius};
  }
  const record={seed:s,irreducibility,factorData,main:one(false),twist:one(true)};
  cubicIdentities(record);
  return record;
 });
}
