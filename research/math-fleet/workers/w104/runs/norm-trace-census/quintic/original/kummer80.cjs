function change(n,lm,pow,d,points,gens) {const q=1n<<BigInt(n),mask=q-1n;const dim=x=>x.toString(2).length-1;
for(let generator of gens) {let table=new Map(),p=1n;
function reduce(v,c){while(v){let row=table.get(dim(v));if(!row)break;v^=row[0];c^=row[1]}return [v,c]}
for(let i=0;i<n;i++){let [v,c]=reduce(p,1n<<BigInt(i));if(!v)break;table.set(dim(v),[v,c]);p=lm(p,generator)}
if(table.size!==n)continue;
let mod=reduce(p,q)[1];function proj(x){let [v,c]=reduce(x,0n);if(v)throw Error('basis projection');return c}
let vals=points.map(x=>pow(x,d)^pow(x^1n,d));if(new Set(vals).size!=1||new Set(points.map(String)).size!==points.length)throw Error('original six');
let y=vals[0],iv=(a,b)=>{let t=0n,u=1n,r=b,s=a;while(s){let k=r/s;[r,s]=[s,r-k*s];[t,u]=[u,t-k*u]}if(r!=1n)throw Error('inverse');return (t%b+b)%b};
let di=iv(d,mask);let inversePoints=points.map(x=>lm(pow(x,d),pow(y,mask-1n)));let invy=pow(pow(y,mask-1n),di);if(!inversePoints.every(x=>(pow(x,di)^pow(x^1n,di))===invy))throw Error('inverse normalization');
return {dimension:n,modulus_hex:'0x'+mod.toString(16),rows:[[d,points,y],[di,inversePoints,invy]].map(([e,zs,k])=>({exponent:String(e),output_hex:'0x'+proj(k).toString(16),inputs_hex:zs.map(z=>'0x'+proj(z).toString(16))}))}
}throw Error('full generator not found')}
function kummer40(j){
 const B=4294967296,M=2**40-1,mask=BigInt(M),q=2n**40n;
 const T=new Uint8Array(65536),exp=new Uint8Array(510),log=new Uint8Array(256);
 let w=1;for(let i=0;i<255;i++){exp[i]=exp[i+255]=w;log[w]=i;w*=2;if(w>255)w^=0x11d}if(w!==1||new Set(exp).size!==255)throw Error('GF256');for(let a=1;a<256;a++)for(let b=1;b<256;b++)T[(a<<8)|b]=exp[log[a]+log[b]];
 const sm=(a,b)=>T[(a<<8)|b],bd=a=>exp[255-log[a]],ss=Uint8Array.from({length:256},(_,a)=>sm(a,a)),sqroot=Uint8Array.from({length:256},(_,a)=>a?exp[(128*log[a])%255]:0);
 const Gamma=Uint8Array.from({length:256},(_,v)=>sm(2,v));
 function pack(a,b,c,d,e){return ((a|(b<<8)|(c<<16)|(d<<24))>>>0)+B*e}
 function add(x,y){return ((x^y)>>>0)+B*(Math.floor(x/B)^Math.floor(y/B))}
 function lin(x,s){return pack(sm(x&255,s[0]),sm((x>>>8)&255,s[1]),sm((x>>>16)&255,s[2]),sm(x>>>24,s[3]),sm(Math.floor(x/B),s[4]))}
 const scale=(x,s)=>pack(sm(x&255,s),sm(x>>>8&255,s),sm(x>>>16&255,s),sm(x>>>24,s),sm(Math.floor(x/B),s));
 function mul(x,y){let a=(x&255)<<8,b=(x>>>8&255)<<8,c=(x>>>16&255)<<8,d=(x>>>24)<<8,e=Math.floor(x/B)<<8,p=y&255,r=y>>>8&255,s=y>>>16&255,t=y>>>24,u=Math.floor(y/B);
 return pack(T[a|p]^Gamma[T[b|u]^T[c|t]^T[d|s]^T[e|r]],T[a|r]^T[b|p]^Gamma[T[c|u]^T[d|t]^T[e|s]],T[a|s]^T[b|r]^T[c|p]^Gamma[T[d|u]^T[e|t]],T[a|t]^T[b|s]^T[c|r]^T[d|p]^Gamma[T[e|u]],T[a|u]^T[b|t]^T[c|s]^T[d|r]^T[e|p])}
 function sq(x){return pack(ss[x&255],Gamma[ss[x>>>24]],ss[x>>>8&255],Gamma[ss[Math.floor(x/B)]],ss[x>>>16&255])}
 const zeta=Array.from({length:5},(_,k)=>exp[(51*j*k)%255]),zeta2=zeta.map(x=>ss[x]),inverseDiag=zeta.map((x,i)=>i?bd(1^x):0);
 const F=x=>lin(x,zeta),F2=x=>lin(x,zeta2);
 function inv(x){if(!x)throw Error('K inverse of zero');let f=F(x),B1=mul(f,F(f)),normPart=mul(B1,F2(B1)),v=mul(x,normPart);if(v===0||v>255)throw Error('norm');return scale(normPart,bd(v))}
 const cube=Array.from({length:256},()=>[]),cubic=Array.from({length:256},()=>[]),as=Array.from({length:256},()=>[]);for(let z=0;z<256;z++){let a=sm(ss[z],z);cube[a].push(z);cubic[a^z].push(z);as[ss[z]^z].push(z)}
 const traceOne=Array.from({length:256},(_,i)=>i).filter(i=>!as[i].length),eta=traceOne[0];
 function roots(d,c,b,a){if(a){let ai=bd(a),k=sm(b,ai),l=sm(c,ai),u=sm(d,ai),p=ss[k]^l,rr=sm(k,l)^u;if(!p)return cube[rr].map(v=>v^k);let t=sqroot[p],val=sm(rr,bd(sm(t,p)));return cubic[val].map(v=>k^sm(t,v))}
 if(b){let bi=bd(b),k=sm(c,bi),u=sm(d,bi);if(!k)return [sqroot[u]];return as[sm(u,bd(ss[k]))].map(x=>sm(k,x))}
 return c?[sm(d,bd(c))]:[]}
 function orig(X,C,t,s,V,seed,it){let J=add(1,mul(s,inv(V))),Z=mul(sq(mul(F(s),X)),mul(J,F(J)));if(!Z||Z>255)throw Error('nonground p');let p=sqroot[bd(Z)],W=mul(mul(F(t),X),inv(add(t,1))),T0=mul(mul(add(1,F(t)),X),inv(t)),den=inv(scale(add(W,T0),p)),YA=sm(p,as[C^eta][0]);
 function lm(x,y){let a=Number(x&mask),b=Number(x>>40n),c=Number(y&mask),d=Number(y>>40n),bD=mul(b,d),ac=mul(a,c);return BigInt(add(ac,scale(bD,eta)))|(BigInt(add(mul(add(a,b),add(c,d)),ac))<<40n)}
 function lp(x,e){let r=1n;while(e){if(e&1n)r=lm(r,x);x=lm(x,x);e>>=1n}return r}
 let Y=BigInt(YA)|(BigInt(p)<<40n),y=lp(Y,1n<<79n),x2=BigInt(mul(den,add(YA,scale(T0,p))))|(BigInt(scale(den,p))<<40n),x=lp(x2,1n<<79n),xs=[];
 let b=q-1n-(1n<<BigInt(8*j)),d=b+(q-1n)*((((1n-b)*(q/2n)%(q+1n))+q+1n)%(q+1n));for(let i=0;i<5;i++){xs.push(x,x^1n);x=lp(x,65536n)}if(new Set(xs).size!==10||!xs.every(v=>(lp(v,d)^lp(v^1n,d))===y))throw Error('original failure');
 let a=change(80,lm,lp,d,xs,Array.from({length:64},(_,k)=>q^BigInt(256+k)));return {packet:{family:'inverse',g:8,h:5,j,expected_base:String(b),fibre_size:10,...a},search:{field:'GF(256)[v]/(v^5+2) using GF(256) polynomial 0x11d',quadratic_extension_eta:eta,seed,it,X,C,t,s,V,p,original_exponent:String(d),original_output:String(y),original_inputs:xs.map(String)}}}
 let rand;
 function sample(seed,limit){let lo=seed>>>0,hi=(seed^0x752824c7)>>>0;rand=()=>{lo^=lo<<13;lo^=lo>>>17;lo^=lo<<5;hi=(Math.imul(1664525,hi)+1013904223)>>>0;return (lo>>>0)+B*(hi>>>24)};
 for(let it=0;it<limit;it++){let X=rand();if(X<256)continue;let I=inv(X),xc=X&255,ic=I&255;if(!ic&&xc)continue;let cs=traceOne;if(ic){let c0=sm(xc,bd(ic));if(as[c0].length)continue;cs=[c0]}
 let X2=sq(X),Xf2=F(X2);
 for(const C of cs){let la=add(X,scale(I,C));if(la<256)continue;let t0=lin(la,inverseDiag),s0=add(t0,sq(t0)),V=add(add(X,X2),C),H=add(s0,V),H2=F2(H),S1=F(sq(s0)),S2=F(S1),L=mul(X2,F2(V)),R=mul(Xf2,V),LS=mul(L,S1),RS=mul(R,S2);let A=add(L,R),bb=add(mul(L,H),mul(R,H2)),cc=add(LS,RS),dd=add(mul(LS,H),mul(RS,H2));if(!(A||bb||cc||dd))throw Error('zero cubic');let sA=A,sB=bb,sC=cc,sD=dd;while(!((sA|sB|sC|sD)&255)){sA=Math.floor(sA/256);sB=Math.floor(sB/256);sC=Math.floor(sC/256);sD=Math.floor(sD/256)}for(const z of roots(sD&255,sC&255,sB&255,sA&255)){if(!as[z].length)continue;if(add(scale(add(scale(add(scale(A,z),bb),z),cc),z),dd)!==0)continue;
 return orig(X,C,add(t0,as[z][0]),add(s0,z),V,seed,it)}
 }}return {seed,limit,exhausted:true}}
 return {sample,roots,as,sm,F,F2,inv,mul,sq,add}}

if(require.main===module){const [j,seed,limit]=process.argv.slice(2).map(Number);if(![1,2].includes(j)||!Number.isSafeInteger(seed)||!Number.isSafeInteger(limit)||limit<1)throw Error('usage: node kummer80.cjs j seed count');const r=kummer40(j).sample(seed,limit);console.log(JSON.stringify(r,null,2));if(!r.packet)process.exitCode=2}
