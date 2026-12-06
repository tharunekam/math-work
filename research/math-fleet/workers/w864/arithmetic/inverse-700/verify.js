"use strict";
function power(x,n,m){let r=1n%m;while(n){if(n&1n)r=r*x%m;x=x*x%m;n>>=1n;}return r;}
function root4(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/4));for(;;){const y=(3n*x+n/(x*x*x))/4n;if(y>=x)return x;x=y;}}
function eligible(t){
 if(t%4===0)return false;
 let m=t;for(let d=2;d*d<=m;d++)if(m%d===0){if(d!==2&&d%8!==1)return false;while(m%d===0)m/=d;}
 return m===1||m===2||m%8===1;
}
function setup(packet,proved,max=700){
 const parts=[],phi=[];
 for(let d=1;d<=max;d++){
  let v=3n**BigInt(d)-1n;for(let m=1;m<d;m++)if(d%m===0){if(v%phi[m])throw Error("cyclotomic division");v/=phi[m];}phi[d]=v;
  const a=packet[d];if(!a){parts[d]=null;continue;}
  if(a.reduce((p,x)=>p*BigInt(x),1n)!==v)throw Error("component product "+d);
  parts[d]=a.every(x=>proved.has(x))?a:null;
 }
 function factors(d){let a=[];for(let m=1;m<=d;m++)if(d%m===0){if(!parts[m])return null;a.push(...parts[m]);}if(a.reduce((v,x)=>v*BigInt(x),1n)!==3n**BigInt(d)-1n)throw Error("full product");return a;}
 return factors;
}
function rad4(t){
 let m=t,r=1n;for(let p=2;p<=m;p++)if(m%p===0){let v=0;while(m%p===0){v++;m/=p;}r*=BigInt(p)**BigInt(Math.ceil(v/4));}return r;
}
function invert(a,m){if(m===1n)return 0n;let b=m,x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y];}return a===1n?(x%m+m)%m:null;}
const mods=[16,17,13,29,37,41,73,89,97,113];
const sieve=mods.map(p=>new Set(Array.from({length:p},(_,i)=>(i**4+1)%p)));
function order(d,fs){
 if(!fs)return {d,complete:false};
 const counts=new Map(),m=rad4(d)**4n;
 for(let v of fs){let p=BigInt(v);if(p===2n&&d%2)counts.set(p,1);else if(p%8n===1n&&m%p!==0n)counts.set(p,(counts.get(p)||0)+1);}
 const halves=[[1n],[1n]];for(let [p,e]of [...counts.entries()].sort((a,b)=>b[1]-a[1])){let j=halves[0].length<halves[1].length?0:1,old=halves[j],fresh=[];for(let q=1n,i=0;i<=e;i++,q*=p)for(let v of old)fresh.push(q*v);halves[j]=fresh;}
 const buckets=new Map();for(let v of halves[0]){let r=v%m;let a=buckets.get(r);if(a)a.push(v);else buckets.set(r,[v]);}
 const hits=[];let congruent=0,survivors=0;for(let b of halves[1]){let r=invert(b%m,m);if(r===null)continue;for(let a of buckets.get(r)||[]){congruent++;let N=a*b;
  if(!mods.every((p,i)=>sieve[i].has(Number(N%BigInt(p)))))continue;survivors++;
  const k=root4(N-1n);if(k>0n&&k**4n===N-1n){if(k**4n%BigInt(d))throw Error("order divisibility");hits.push({k:String(k),N:String(N),prime:fs.includes(String(N)),passes:power(3n,k**4n,N)===1n});}
 }}
 hits.sort((a,b)=>BigInt(a.k)<BigInt(b.k)?-1:1);
 return {d,complete:true,modulus:String(m),halfSizes:halves.map(a=>a.length),congruent,survivors,hits};
}
function cofactor(t,factors){
 if(!eligible(t))return {t,complete:true,reason:"fourth-root residue"};
 if(t%2===0){let d=1,r=3%t;while(r!==1&&d<=t){r=r*3%t;d++;}if(r!==1||d%2===0||d%3===0)return {t,complete:true,reason:"odd parameter prime to six",orderModT:r===1?d:null};}
 const fs=factors(t-1);if(!fs)return {t,complete:false};const hits=[];for(const s of new Set(fs)){const N=BigInt(t)*BigInt(s),k=root4(N-1n);if(k>0n&&k**4n===N-1n)hits.push({k:String(k),N:String(N),q:s,passes:power(3n,k**4n,N)===1n});}
 return {t,complete:true,reason:"prime divisors of 3^(t-1)-1",primeDivisors:new Set(fs).size,hits};
}
module.exports={setup,order,cofactor};
