"use strict";
function alternatePalette(root){
 const m=BigInt(root.m),base=m*m,cap=2n*m,f=[0n,1n],P=[],sieve=new Uint8Array(5001);
 while(f.at(-1)<=cap)f.push(f.at(-1)+f.at(-2));for(let i=2;i<sieve.length;i++)if(!sieve[i]){if(i>2)P.push(i);for(let k=i*i;k<sieve.length;k+=i)sieve[k]=1;}
 let tables=null;
 function make(cap0){const by=new Map();for(let j=2;f[j]*f[j]+1n<=cap0;j++){const ss=f[j]*f[j];for(let i=2;i<f.length;i++){
   const h=f[i]+ss;if(h>cap0)break;if(!((f[i]|f[j])&1n)||by.has(h))continue;by.set(h,[i,j]);}}
 const vals=[[],[]];for(const [h,[i,j]] of by)vals[Number(h%2n)].push({h,i,j});
 for(const v of vals)v.sort((a,b)=>a.h<b.h?-1:a.h>b.h?1:0);return vals;}
 function strong(n,b){let e=n-1n,s=0;while(!(e&1n)){s++;e>>=1n;}let r=1n,a=BigInt(b);for(;e;e>>=1n,a=a*a%n)if(e&1n)r=r*a%n;if(r===1n||r===n-1n)return true;
 for(let j=1;j<s;j++){r=r*r%n;if(r===n-1n)return true;}return false;}
 let firstCap=10n**44n;if(firstCap>cap)firstCap=cap;const first=make(firstCap);
 function one(row){const u=BigInt(row.u),n=base+u,i=row.i,j=row.j;if(u!==f[i]+f[j]*f[j]||u>cap||!((f[i]|f[j])&1n))throw Error("domain");
 const mod=P.map(k=>Number(n%BigInt(k))),parity=Number(u&1n);let tested=0,steps=0;
 function search(vals,start){for(let k=start;k<vals.length;k++){
 const v=vals[k],h=v.h;if(h===u)continue;if(!v.mods){const h0=h;v.mods=Uint16Array.from(P,p=>Number(h0%BigInt(p)));}
 steps++;let ok=true;for(let a=0;a<P.length;a++)if(mod[a]===v.mods[a]){ok=false;break;}if(!ok)continue;
 const p=n-h;tested++;if(!strong(p,2)||!strong(p,3)||!strong(p,5))continue;
 if(p===base||p%2n===0n||p<3n||!(f[v.i]&1n||f[v.j]&1n)||p+f[v.i]+f[v.j]*f[v.j]!==n)throw Error("alternative mismatch");
 return {u:row.u,i,j,s:v.i,t:v.j,p:String(p),D:String(base-p),trial_after_parity:steps,strong_tested:tested};}return null;}
 let r=search(first[parity],0);
 if(!r&&firstCap<cap){if(!tables)tables=make(cap);r=search(tables[parity],first[parity].length);}
 if(!r)throw Error("no candidate in bounded alternative palette: "+u);return r;
 }
 return one;
}
if(typeof module!=="undefined")module.exports={alternatePalette};
