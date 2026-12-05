"use strict";
function smallTorus(mid,D,u,a){
 const q=2**mid,M=q-1,len=q*q-1;
 const rem=(p,d)=>{while(p&&Math.clz32(p)<=Math.clz32(d))p^=d<<(Math.clz32(d)-Math.clz32(p));return p;};
 function gcd(p,d){while(d)[p,d]=[d,p%d];return p;}
 function pg(p,d){while(d)[p,d]=[d,rem(p,d)];return p;}
 let mod=q+1;
 function multiply(x,y){let r=0;while(y){if(y&1)r^=x;x*=2;if(x&q)x^=mod;y>>=1;}return r;}
 for(;;mod+=2){let x=2,ok=true;for(let j=1;j<=mid;j++){x=multiply(x,x);if(j<=mid/2&&pg(x^2,mod)!==1){ok=false;break;}}if(ok&&x===2)break;}
 const ex=new Uint32Array(2*M),log=new Uint32Array(q);
 let gen=1;for(;;){gen++;let v=gen,i=1;while(v!==1){v=multiply(v,gen);i++;}if(i===M)break;}
 for(let i=0,v=1;i<M;i++,v=multiply(v,gen)){ex[i]=ex[i+M]=v;log[v]=i;}
 const mul=(x,y)=>x&&y?ex[log[x]+log[y]]:0, pow=(x,n)=>x?ex[((log[x]*(n%M))%M+M)%M]:n?0:1;
 const trace=(x)=>{let s=0;for(let j=0;j<mid;j++,x=mul(x,x))s^=x;return s;};
 const eta=Array.from({length:q},(_,i)=>i).find(z=>trace(z));
 const asl=new Map();for(let x=0;x<q;x++)asl.set(mul(x,x)^x,x);
 const el=(x,y)=>{const x0=x%q,x1=Math.floor(x/q),y0=y%q,y1=Math.floor(y/q),p=mul(x1,y1);return (mul(x0,y0)^mul(p,eta))+q*(mul(x0,y1)^mul(x1,y0)^p);};
 function ep(x,e){let v=1;while(e){if(e%2)v=el(v,x);x=el(x,x);e=Math.floor(e/2);}return v;}
 const b=(2**a*D)%M;
 let d=u%(q+1);while(d%M!==b)d+=q+1;if(!d)d=len;
 const ground=Array.from({length:q},()=>[]);for(let x=0;x<q;x++)ground[pow(x,b)^pow(x^1,b)].push(x);
 let count=0,witness=null,conicIdentities=0;
 function reversed(i,z){let p=0,v=1;for(let k=1;k<i;k++){const w=v^mul(z,p);p=v;v=w;}return v;}
 for(let s=1;s<q;s++)if(trace(s)===1){const n=mul(s,s),xi=q+asl.get(n^eta),pred=mul(pow(s,b-u),mul(reversed(u,s),reversed(u,s)));
   if(ep(xi,d)^ep(xi^1,d)^pred)throw Error("wrong conic formula");
   conicIdentities++;
   if(ground[pred].length>=4){count++;if(!witness){const xs=ground[pred].slice(0,4).concat(xi,xi^1);if(new Set(xs).size!==6||xs.some(x=>(ep(x,d)^ep(x^1,d))!==pred))throw Error("false physical witness");witness={s,n,y:pred,inputs:xs};}}
 }
 return {m:mid,D,u,a,b,d,modulus:mod,extensionShift:eta,conicIdentities,count,witness,unit:gcd(d,len)===1};
}
for(const m of [6,7,8,9,10,11])for(const u of [3,5,7,9,11])for(const D of [7,11,19,23])console.log(JSON.stringify(smallTorus(m,D,u,Math.floor(m/2)+(u+D)%5-2)));
