function smallSignedCorePencil(g,k,pm,tau,side){
const sq=x=>[0,1,3,2][x];function mul(a,b){let r=0;if(b&1)r^=a;if(b&2)r^=[0,2,3,1][a];return r}
function plus(map,e,a){const b=(map.get(e)||0)^a;if(b)map.set(e,b);else map.delete(e)}
function red(ph){let out=new Map();for(let [e,l] of ph){while(e&&e%2===0){e/=2;l=sq(l)}plus(out,e,l)}return out}
const H=2**(k+1),C=pm===1?2:3,B=new Map([[0,tau^C^side]]);plus(B,1,1);plus(B,2,1);for(let i=0;i<=k+1;i++)plus(B,2**i,1);const P=new Map();
 if(g===1){for(let [e,l] of B){plus(P,8+e,l);plus(P,e,l)}}
 else if(g===3){plus(P,0,1);plus(P,8,1);for(let [e,l] of B){plus(P,e+4,l);plus(P,e+8,l)}}
 else if(g===5){plus(P,0,1);plus(P,4,1);for(let [e,l] of B){for(let j of [0,4,8])plus(P,e+j,l)}}
 else throw Error('core');
 const F=new Map([...P].map(([e,l])=>[e-H,l]));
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
function curvedMidpoint(pm,tau,delta){
 const mt=(a,b)=>((b&1)?a:0)^((b&2)?[0,2,3,1][a]:0);
 const tr=x=>{while(x.length&&!x.at(-1))x.pop();return x};
 const add=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)^(b[i]||0)));
 function mul(a,b){let z=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]^=mt(a[i],b[j]);return tr(z)}
 const sq=a=>mul(a,a),der=a=>tr(a.slice(1).map((v,i)=>i%2?0:v));
 function rem(a,b){a=a.slice();while(a.length>=b.length){let k=a.length-b.length,lead=mt(a.at(-1),[0,1,3,2][b.at(-1)]);for(let i=0;i<b.length;i++)a[k+i]^=mt(lead,b[i]);tr(a)}return a}
 let t=add(mul(sq([2,1]),[2,1]),[2]),g=add(mul(sq([3,1]),[3,1]),[3]),C=tau^(pm===1?2:3)^1^delta;
 let P=add(sq(t),mul(add(add([C,1],g),sq(g)),mul(t,add([1],t))));
 let gcd=(a,b)=>b.length?gcd(b,rem(a,b)):a;if(gcd(t,g).length!==1||gcd(g,der(g)).length!==1)throw Error('intersecting or repeated poles');
 return {pm,tau,delta,C,t,g,P,residues:[1,2,3].map(l=>rem(add(mul([l],sq(der(P))),mul(P,sq(der(g)))),g))}
}
function curvedActual(p){
 const Q=2**p,M=Q-1,ex=new Uint32Array(2*M),lg=new Uint32Array(Q);let mod;
 for(mod=Q+1;mod<2*Q;mod+=2){let v=1,k=0;do{lg[v]=k;ex[k]=ex[k+M]=v;k++;v*=2;if(v>=Q)v^=mod}while(v!==1&&k<M);if(k===M&&v===1)break}
 const sm=(a,b)=>a&&b?ex[lg[a]+lg[b]]:0;
 function mul(x,y){let a=x%Q,b=Math.floor(x/Q),c=y%Q,d=Math.floor(y/Q),z=sm(a,c);return (z^sm(b,d))+Q*(sm(a^b,c^d)^z)}
 function inv(x){let a=x%Q,b=Math.floor(x/Q),nor=sm(a,a^b)^sm(b,b);if(!nor)throw Error('zero');let ii=ex[M-lg[nor]];return sm(a^b,ii)+Q*sm(b,ii)}
 const tr=new Uint8Array(Q);for(let a=0;a<Q;a++){let x=a,v=0;for(let i=0;i<p;i++){v^=x;x=sm(x,x)}if(v>1)throw Error('trace');tr[a]=v}
const cc=Q^(p%4===3?1:0);let vals=[0,1].map(delta=>[0,0]);for(let a=0;a<Q;a++){
 let w=a+Q,t=mul(mul(w,w),w)^Q,tb=t^Math.floor(t/Q),tau=tr[sm(sm(a,a),a)],z=mul(t,t);z=mul(z,z);
 let v=z,S=0,last=0;for(let j=0;j<p+2;j++){S^=v;last=v;v=mul(v,v)}
 for(let delta=0;delta<2;delta++){let direct=mul(mul(z,z^mul(S^delta,z^1)),inv(last));
 let g=mul(t^mul(a^tau^cc^1^delta^tb^mul(tb,tb),t^1),t);g=mul(g,inv(mul(tb,tb)));let fourth=mul(g,g);fourth=mul(fourth,fourth);if(fourth!==direct)throw Error('curved midpoint');
 if(tr[direct%Q]===1&&tr[Math.floor(direct/Q)]===0)vals[delta][tau]++}}
 for(let v of vals)for(let c of v)if(8*c+1e-8<Q-98*Math.sqrt(Q)-7)throw Error('rank bound');return {p,counts:vals,mod}
}
function primeFactors(n){let rest=n,fs=[];for(let t=2;t*t<=rest;t++){if(rest%t)continue;fs.push(t);while(!(rest%t))rest/=t}if(rest>1)fs.push(rest);return fs}
function primitive(g){const Q=2**g,M=Q-1,fs=primeFactors(M);for(let p=Q+1;p<2*Q;p+=2){function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=Q)x^=p}return r}function pow(k){let a=2,v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>>=1}return v}if(g===1)return 3;if(pow(M)===1&&fs.every(t=>pow(M/t)!==1))return p}throw Error('primitive')}

function oddTorusFinite(u,p){
 const c=2,m=2*p,n=4*p,B=2**p,sh=BigInt(p),bb=BigInt(B),Q=bb*bb,mask=Q-1n,M=Q*Q-1n,mod=primitive(p),b=1n+(1n<<BigInt(c));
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
 for(let s=0;s<m;s++)for(let delta=0;delta<2;delta++){
   let r=(1n<<BigInt(s))+(delta?BigInt(u):-BigInt(u)),d=(b%mask)+mask*((((r-b%mask)*(Q/2n))%(Q+1n)+Q+1n)%(Q+1n));let row={s,delta,r:String(r),d:String(d)};rows.push(row);
   if(gcd(r<0n?-r:r,Q+1n)!==1n){row.reason='nonunit';continue}
   const rb=(r%(Q+1n)+Q+1n)%(Q+1n);if(rb===9n||rb===Q+1n-9n){row.reason='mixed-nine';continue}
   let rotation=-1;for(let j=0;j<m;j++){let v=1n<<BigInt(j);if(rb===v||rb===Q+1n-v){rotation=j;break}}
   if(rotation>=0){row.reason=(b*(1n<<BigInt((m-rotation)%m))%mask===(1n+(1n<<BigInt(p+1)))%mask)?'Bracken-Leander':'other dyadic ground';continue}
   let know=false;for(let i=0;i<1000;i++){let v=BigInt(random())+bb*BigInt(random()),z=km(v,v)^v^bb,y=lp(Q+v,d)/Q;if(rel(y)!==1n)continue;
     const a=ground(y^1n),xs=[a,a^1n,a^bb,a^bb^1n,Q+v,Q+(v^1n)];
     if(new Set(xs).size!==6||xs.some(x=>(lp(x,d)^lp(x^1n,d))!==y))throw Error('physical input');
     Object.assign(row,{z:String(z),y:String(y),inputs:xs.map(String)});know=true;break
   }
   if(!know)row.reason='unresolved';
 }
 return {u,p,m,n,base_polynomial:mod,quadratic_coefficient:String(bb),rows}
}
const gs=[3,5];for(const g of gs){let pencil=[];for(let k=-1;k<=4;k++)for(let pm of [1,3])for(let t of [0,1])for(let side of [0,1])pencil.push(smallSignedCorePencil(g,k,pm,t,side));let finite=[3,5,7,9,11,13].map(p=>oddTorusFinite(g,p));if(finite.some(p=>p.rows.some(t=>t.reason==='unresolved')))throw Error('residual');console.log(JSON.stringify({g,main_zeros:pencil.filter(r=>!r.A).map(r=>[r.k,r.pm,r.tau,r.side]),physical_values:6*finite.reduce((s,r)=>s+r.rows.filter(t=>t.inputs).length,0)}));}for(let pm of [1,3])for(let t of [0,1])for(let d of [0,1])if(curvedMidpoint(pm,t,d).residues.some(x=>!x.length))throw Error('pole');console.log(JSON.stringify([3,5,7,9,11,13,15].map(curvedActual)));