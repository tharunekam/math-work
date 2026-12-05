"use strict";
const path=require("path"),fs=require("fs"),crypto=require("crypto");
function kasamiField(m) {
 const M=(1n<<BigInt(m))-1n,top=1n<<BigInt(m),mask=M;
 function bitlen(a){return a===0n?0:a.toString(2).length;}
 function polyRem(a,b){const n=bitlen(b);while(a&&bitlen(a)>=n){a^=b<<BigInt(bitlen(a)-n);}return a;}
 function polyGcd(a,b){while(b){let c=polyRem(a,b);a=b;b=c;}return a;}
 const spread=Array.from({length:256},(_,v)=>{let a=0n;for(let i=0;i<8;i++)if(v&(1<<i))a|=1n<<BigInt(2*i);return a;});
 const bytes=Math.ceil(m/8),shift=BigInt(m),rem8=new Array(256);
 let modulus=0n;
 function setMod(f){modulus=f;for(let i=0;i<256;i++)rem8[i]=polyRem(BigInt(i)<<shift,f);}
 function mod(a){for(let i=Math.ceil((2*m-m)/8)-1;i>=0;i--){let k=BigInt(8*i);const c=Number((a>>(shift+k))&255n);if(c)a^=((BigInt(c)<<shift)^rem8[c])<<k;}return a;}
 function sqr(x){let out=0n;for(let i=0;x;i++){out^=spread[Number(x&255n)]<<BigInt(i*16);x>>=8n;}return mod(out);}
 function mul(x,y){let tab=[0n,x,x<<1n,(x<<1n)^x];for(let bit=2;bit<=3;bit++){const v=x<<BigInt(bit),l=tab.length;for(let i=0;i<l;i++)tab.push(tab[i]^v);}
    let out=0n;for(let i=0;y;i++){out^=tab[Number(y&15n)]<<BigInt(i*4);y>>=4n;}return mod(out);}
 function pow(x,e){let z=1n;while(e){if(e&1n)z=mul(z,x);e>>=1n;if(e)x=sqr(x);}return z;}
 function frob(x,k){for(let i=0;i<k;i++)x=sqr(x);return x;}
 const divisors=[];let d=m;for(let i=2;i*i<=d;i++)if(d%i===0){divisors.push(m/i);while(d%i===0)d/=i;}if(d>1)divisors.push(m/d);
 function isIrred(f){setMod(f);let x=2n;for(let i=1;i<=m;i++){x=sqr(x);if(divisors.includes(i)&&polyGcd(x^2n,f)!==1n)return false;}return x===2n;}
 let chosen=0n;
 for(let i=1;i<m;i++)if(isIrred(top|(1n<<BigInt(i))|1n)){chosen=modulus;break;}
 if(!chosen)for(let a=1;a<m && !chosen;a++)for(let b=a+1;b<m&&!chosen;b++)for(let c=b+1;c<m&&!chosen;c++)if(isIrred(top|(1n<<BigInt(a))|(1n<<BigInt(b))|(1n<<BigInt(c))|1n)){chosen=modulus;}
 if(!chosen)throw Error("field search exhausted");
 function trace(x){let s=0n,v=x;for(let i=0;i<m;i++){s^=v;v=sqr(v);}if(s>1n)throw Error("bad trace");return Number(s);}
 const traceMask=Array.from({length:m},(_,i)=>trace(1n<<BigInt(i))).reduce((a,b,i)=>a|(BigInt(b)<<BigInt(i)),0n);
 function fastTrace(x){let n=x&traceMask, v=0;while(n){n&=n-1n;v^=1;}return v;}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function inverse(a,b){let x=1n,y=0n,u=a,v=b;while(v){const q=u/v;[u,v]=[v,u%v];[x,y]=[y,x-q*y];}if(u!==1n)throw Error("nonunit");return (x%b+b)%b;}
 return {m,M,modulus,traceMask,sqr,mul,pow,frob,fastTrace,gcd,inverse};
}
function kasamiPrimeCertificate(p){
 const m=2*p,F=kasamiField(m),{M,gcd,inverse,sqr,mul,pow,frob,fastTrace}=F;
 let xstate=0xd1b54a32d192ed03n;
 function next(){xstate=BigInt.asUintN(64,xstate^(xstate<<13n));xstate^=xstate>>7n;xstate=BigInt.asUintN(64,xstate^(xstate<<17n));return xstate;}
 function sample(){let a=0n;for(let i=0;i<m;i+=64)a|=next()<<BigInt(i);return a&M;}
 const rows=[];
 for(let j=2;j<m;j+=2){
   const rho=1n<<BigInt(j),D=rho*rho-rho+1n;
   const rotations=[];
   for(let a=0;a<m;a++){
     const b=((1n<<BigInt(a))*D)%M,t=(b-1n+M)%M,g=gcd(t,M);
     if(g>1n)rotations.push({a,g:g.toString()});
     else{const e=((1n<<BigInt(a))*inverse(t,M))%M;rotations.push({a,e,seed:null});}
   }
   let remain=rotations.filter(r=>"seed" in r).length;
   const seeds=[];
   for(let trial=0;remain && trial<120;trial++){
     const z=sample(),v=frob(z,j)^z^1n,w=frob(z,(3*j)%m)^z^1n;
     const baseY=mul(w,pow(pow(v,D%M),M-1n));
     const powers=[baseY];for(let i=1;i<m;i++)powers.push(sqr(powers[i-1]));
     let used=false;
     for(const row of rotations)if("seed" in row && row.seed===null){
       let e=row.e,n=1n,index=0;while(e){if(e&1n)n=mul(n,powers[index]);index++;e>>=1n;}
       if(fastTrace(n)===1){row.seed=seeds.length;row.norm=sqr(n).toString(16);used=true;remain--;}
     }
     if(used)seeds.push(z.toString(16));
   }
   rows.push({j,seeds,rotations:rotations.map(({a,g,seed,norm})=>g?{a,g}:{a,seed,norm}),missing:remain});
 }
 return {m,p,modulus:F.modulus.toString(16),rows};
}
function compactKasami(c){
 const letters="0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
 return {p:c.p,m:c.m,modulus:c.modulus,rows:c.rows.map(r=>({j:r.j,z:r.seeds,picks:r.rotations.map(s=>s.g?"-":s.seed===null?"?":letters[s.seed]).join("")}))};
}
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
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"extended-anchor-results.json"),"utf8"));
const requested=process.argv.slice(2).map(Number);
for(const row of expected.filter(r=>!requested.length||requested.includes(r.p))){
 const compact=compactKasami(kasamiPrimeCertificate(row.p)),data=JSON.stringify(compact)+"\n";
 const sha=crypto.createHash("sha256").update(data).digest("hex");
 if(sha!==row.sha256||compact.modulus!==row.modulus)throw Error("anchor digest mismatch");
 const v=replayKasami(compact);for(const field of Object.keys(v))if(v[field]!==row[field])throw Error("independent proof mismatch");
 console.log(JSON.stringify({...v,sha256:sha}));
}
