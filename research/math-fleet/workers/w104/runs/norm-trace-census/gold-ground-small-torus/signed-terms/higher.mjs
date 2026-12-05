function higherPencil(c,k,pm,tau,side){
const sq=x=>[0,1,3,2][x];function mul(a,b){let r=0;if(b&1)r^=a;if(b&2)r^=[0,2,3,1][a];return r}
function plus(map,e,a){const b=(map.get(e)||0)^a;if(b)map.set(e,b);else map.delete(e)}
function red(ph){let out=new Map();for(let [e,l] of ph){while(e&&e%2===0){e/=2;l=sq(l)}plus(out,e,l)}return out}
const H=2**(k+1),C=pm===1?2:3,B=new Map([[0,tau^C^side]]);plus(B,1,1);plus(B,2,1);for(let i=0;i<=k+1;i++)plus(B,2**i,1);const F=new Map();for(let [e,l] of B){plus(F,2**(c+1)-H+e,l);plus(F,e-H,l)}
let phases=[],A=0,Bw=0,E=0;for(let ep=0;ep<2;ep++)for(let l=0;l<4;l++){let polynomial=new Map(),finite=new Map();plus(polynomial,1,ep);
for(let [e,c] of F){const v=mul(l,c);if(e<0){plus(finite,e,v);continue}
 // v=a+omega^2, conjugate coordinate a+omega.
 for(let j=0;j<=e;j++)if((j&e)===j){let v1=v;for(let i=0;i<e-j;i++)v1=mul(v1,3);plus(polynomial,j,v1^sq(v1))}
}
const rp=red(polynomial),rf=red(finite),constant=rp.get(0)||0;rp.delete(0);if(constant>1||[...rp.values()].some(x=>x!==1))throw Error('descent');
const pole=-Math.min(0,...rf.keys()),inf=Math.max(0,...rp.keys()),num=(pole?2:0)+(inf?1:0);const sign=(ep*tau^(l>=2?1:0)^constant)?-1:1;
if(!num)A+=sign;else {Bw+=2*pole+inf+num-2;E+=inf?0:1}phases.push([ep,l,pole,inf,constant,sign])
}return {k,pm,tau,side,A,B:Bw,E,phases}
}
function primeFactors(n){let rest=n,fs=[];for(let t=2;t*t<=rest;t++){if(rest%t)continue;fs.push(t);while(!(rest%t))rest/=t}if(rest>1)fs.push(rest);return fs}
function primitive(g){const Q=2**g,M=Q-1,fs=primeFactors(M);for(let p=Q+1;p<2*Q;p+=2){function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=Q)x^=p}return r}function pow(k){let a=2,v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>>=1}return v}if(g===1)return 3;if(pow(M)===1&&fs.every(t=>pow(M/t)!==1))return p}throw Error('primitive')}

function higherFinite(c,p){
 const m=2*p,n=4*p,B=2**p,sh=BigInt(p),bb=BigInt(B),Q=bb*bb,mask=Q-1n,M=Q*Q-1n,mod=primitive(p),b=1n+(1n<<BigInt(c));
 const gcd=(x,y)=>y?gcd(y,x%y):x;if(gcd(c,m)!==2)return {c,p,reason:'ground derivative kernel',ground_uniformity:String(1n<<BigInt(gcd(c,m)))};
 let log=null,exp=null;if(p<=15){log=new Uint32Array(B);exp=new Uint32Array(2*(B-1));let x=1;for(let j=0;j<B-1;j++){exp[j]=exp[j+B-1]=x;log[x]=j;x*=2;if(x>=B)x^=mod}}
 function sm(a,b){if(log)return a&&b?exp[log[a]+log[b]]:0;let r=0;while(b){if(b&1)r^=a;b>>>=1;a*=2;if(a>=B)a^=mod}return r}
 function km(x,y){let a=Number(x&(bb-1n)),b=Number(x>>sh),d=Number(y&(bb-1n)),e=Number(y>>sh),ac=sm(a,d);return BigInt(ac^sm(b,e))+(BigInt(sm(a^b,d^e)^ac)<<sh)}
 function kp(x,e){let u=1n;while(e){if(e&1n)u=km(u,x);x=km(x,x);e>>=1n}return u}
 function fr(x,e){for(let i=0;i<e;i++)x=km(x,x);return x}
 function trace(x){let t=0;for(let i=0;i<p;i++){t^=x;x=sm(x,x)}return t}
 function rel(x){return BigInt(trace(Number(x%(bb))))+bb*BigInt(trace(Number(x>>sh)))}
 function lin(map){const piv=[],pre=[];function red(x,a){while(x){let k=x.toString(2).length-1;if(!piv[k])break;x^=piv[k];a^=pre[k]}return [x,a]}
   for(let i=0;i<m;i++){let e=1n<<BigInt(i),[x,a]=red(map(e),e);if(x){let k=x.toString(2).length-1;piv[k]=x;pre[k]=a}}return t=>{let [x,a]=red(t,0n);if(x)throw Error('unsolvable');return a}}
 const sec=lin(x=>km(x,x)^x),ground=lin(x=>fr(x,c)^x);
 function lm(x,y){let a=x&mask,b=x/Q,u=y&mask,v=y/Q,ac=km(a,u),bd=km(b,v);return (ac^km(bb,bd))+Q*(km(a^b,u^v)^ac)}
 function lp(x,e){let u=1n;while(e){if(e&1n)u=lm(u,x);x=lm(x,x);e>>=1n}return u}
 let rows=[];let rand=(159731+p*1909+c*31)>>>0;const random=()=>{rand^=rand<<13;rand^=rand>>>17;rand^=rand<<5;return (rand>>>0)%B};
 for(let s=1;s<m;s++)for(let delta=0;delta<2;delta++){
   let r=(1n<<BigInt(s))+(delta?1n:-1n),d=(b%mask)+mask*((((r-b%mask)*(Q/2n))%(Q+1n)+Q+1n)%(Q+1n));let row={s,delta,r:String(r),d:String(d)};rows.push(row);
   if(gcd(r,Q+1n)!==1n){row.reason='nonunit';continue}
   if(r===1n){row.reason=((c-p-1)%m===0)?'Bracken-Leander':'other dyadic ground';continue}
   if(s===c%m){row.reason='binary weight at most two after conjugation';continue}
   if(p===3&&r<=511n){row.reason='complete degree-twelve table';continue}
   let know=false;for(let i=0;i<6000;i++){let lo=random(),hi=i<200?1:random();if(trace(hi)!==1)continue;let z=BigInt(lo)+bb*BigInt(hi),S=0n,t=z,last=0n;
     for(let j=0;j<s;j++){S^=t;last=t;t=km(t,t)}
     const y=km(fr(z,c-1),km(S^BigInt(delta),kp(last,Q-2n)));if(rel(y)!==1n)continue;
     const a=ground(y^1n),v=sec(z^bb),xs=[a,a^1n,a^bb,a^bb^1n,Q+v,Q+(v^1n)];
     if(new Set(xs).size!==6||xs.some(x=>(lp(x,d)^lp(x^1n,d))!==y))throw Error('physical input');
     Object.assign(row,{z:String(z),y:String(y),inputs:xs.map(String)});know=true;break
   }
   if(!know)row.reason='unresolved';
 }
 return {c,p,m,n,base_polynomial:mod,quadratic_coefficient:String(bb),rows}
}
const plans=[[4,17],[6,21],[8,25]];const info=plans.map(([c,maxP])=>{let fields=[];for(let p=3;p<=maxP;p+=2)fields.push(higherFinite(c,p));let ranks=[];for(let k=-1;k<=c+2;k++)for(let pm of [1,3])for(let tau of [0,1])for(let side of [0,1])ranks.push(higherPencil(c,k,pm,tau,side));if(ranks.some(a=>a.A!==1)||fields.some(p=>p.rows?.some(v=>v.reason==='unresolved')))throw Error('unresolved');return {c,rank:Math.max(...ranks.map(t=>t.B)),physical:fields.reduce((n,p)=>n+6*(p.rows||[]).filter(r=>r.inputs).length,0)}});console.log(JSON.stringify(info,null,2));
