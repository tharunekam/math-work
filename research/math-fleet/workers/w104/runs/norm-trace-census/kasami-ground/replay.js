"use strict";
const fs=require("fs");
const path=require("path");
function replayKasami(c){
 const {m,p}=c,M=(1n<<BigInt(m))-1n,f=BigInt("0x"+c.modulus);
 const cut=(u,v)=>{const n=v.toString(2).length;let d;while(u&&(d=u.toString(2).length-n)>=0)u^=v<<BigInt(d);return u;};
 function gcdPoly(u,v){while(v){const r=cut(u,v);u=v;v=r;}return u;}
 const high=Array.from({length:256},(_,i)=>cut(BigInt(i)<<BigInt(m),f));
 function red(a){for(let index=Math.floor((m-2)/8);index>=0;index--){const q=BigInt(index*8), k=BigInt(m)+q;let lead=(a>>k)&255n;if(lead)a^=(lead<<k)^(high[Number(lead)]<<q);}return a;}
 const sqbyte=Array.from({length:256},(_,i)=>{let y=0n;for(let j=0;j<8;j++)if(i&(1<<j))y|=1n<<BigInt(2*j);return y;});
 function sq(u){let a=0n;for(let i=0;u;i++,u>>=8n)a|=sqbyte[Number(u&255n)]<<BigInt(i*16);return red(a);}
 function mul(u,v){let y=0n;const table=[0n,u];for(let i=1;i<4;i++){const old=table.slice();for(const t of old)table.push(t^(u<<BigInt(i)));}for(let i=0;v;i++,v>>=4n)y^=table[Number(v&15n)]<<BigInt(i*4);return red(y);}
 function pow(u,n){let v=1n;for(;n;n>>=1n,u=sq(u))if(n&1n)v=mul(u,v);return v;}
 function tr(u){let v=0n;for(let j=0;j<m;j++,u=sq(u))v^=u;return v;}
 const assert=(s,d)=>{if(!s)throw Error(m+" "+d);};
 let xx=2n;for(let t=1;t<=m;t++){xx=sq(xx);if(Array.from({length:m},(_,i)=>i+2).filter(d=>m%d===0&&Array.from({length:d-2},(_,i)=>i+2).every(k=>d%k!==0)).some(d=>t===m/d))assert(gcdPoly(xx^2n,f)===1n,"not irreducible");}assert(xx===2n,"not a field");
 let w=1n;for(let k=2n;w===1n;k++)w=pow(k,M/3n);assert((sq(w)^w)===1n,"wrong F4");
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 function inv(a){let n=M,v=0n,s=1n;while(a){const q=n/a;[n,a]=[a,n%a];[v,s]=[s,v-q*s];}assert(n===1n,"not invertible");return (v%M+M)%M;}
 const code="0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";let radial=0,conic=0,exceptions=0;
 for(const r of c.rows){
   const q=1n<<BigInt(r.j),D=q*q-q+1n;
   const origin=r.z.map(raw=>{const z=BigInt("0x"+raw),den=pow(z,q)^z^1n;
     const xi=[0n,1n,w,w^1n].map(k=>mul(pow(z^k,q+1n),pow(den,M-1n)));
     assert(new Set(xi).size===4,"ground labels repeat");
     const yy=xi.map(x=>pow(x,D%M)^pow(x^1n,D%M));
     assert(yy[0]!==0n&&new Set(yy).size===1,"ground labels are not a common fibre");
     return yy[0];
   });
   assert(r.picks.length===m,"rotation coverage");
   for(let a=0;a<m;a++){
     const b=((1n<<BigInt(a))*D)%M,t=(b+M-1n)%M,k=r.picks[a];
     if(k==="-"){assert(gcd(t,M)>1n,"wrong radial witness");radial++;continue;}
     assert(gcd(t,M)===1n,"not a unit");
     if(k==="?"){assert(m===6&&(b===26n||b===38n),"unexpected exception");exceptions++;continue;}
     const y=origin[code.indexOf(k)];assert(y!==undefined,"seed index");
     const e=((1n<<BigInt(a))*inv(t))%M;
     const s=pow(y,e);assert(tr(s)===1n,"trace obstruction violated");
     conic++;
   }
 }
 const indices=Array.from({length:m-1},(_,i)=>i+1).filter(j=>gcd(BigInt(j),BigInt(m))===2n); assert(indices.length===c.rows.length&&indices.every(j=>c.rows.some(r=>r.j===j)),"orientation coverage");
 return {p,m,radial,conic,exceptionalRotations:exceptions};
}
function scanTwelve(){
 const m=12,mod=0x1009,M=4095;
 function mul(a,b){let n=0;for(;b;b>>=1){if(b&1)n^=a;a<<=1;if(a&4096)a^=mod;}return n;}
 function power(a,k){let p=1;for(;k;k>>=1,a=mul(a,a))if(k&1)p=mul(p,a);return p;}
 return [26,38].map(b=>{let d=1;while(d%63!==b)d+=65;
    const outputs=Array.from({length:4096},(_,x)=>power(x,d)^power(x^1,d)),counts=new Uint16Array(4096);for(const t of outputs)counts[t]++;
    const delta=Math.max(...counts),target=counts.indexOf(delta),inputs=Array.from({length:4096},(_,x)=>x).filter(x=>outputs[x]===target);if(delta!==(b===26?4:8))throw Error("ambient exception");
    const orbit=new Set();for(let u=1;u<=M;u++)if((u*d)%M===1){for(let i=0;i<12;i++){orbit.add((d*2**i)%M);orbit.add((u*2**i)%M);}break;}
    return {b,d,delta,target,inputs,orbitMin:Math.min(...orbit)};});
}
for(const arg of process.argv.slice(2).length?process.argv.slice(2):["anchors-a.json","anchors-b.json","anchors-c.json"]){ const rows=JSON.parse(fs.readFileSync(path.join(__dirname,arg),"utf8"));for(const row of rows)console.log(JSON.stringify(replayKasami(row))); }
console.log(JSON.stringify(scanTwelve()));
