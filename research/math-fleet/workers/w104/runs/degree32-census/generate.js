"use strict";
const fs=require("node:fs"),path=require("node:path");
function field32(){
 const Q=65536,M=65535,R=65537,N=4294967295;
 let red=0;
 function binaryMul(x,y){let a=0;while(y){if(y&1)a=(a^x)>>>0;y>>>=1;const carry=x>>>31;x=(x<<1)>>>0;if(carry)x=(x^red)>>>0;}return a;}
 function binaryPower(x,d){let a=1;while(d){if(d%2)a=binaryMul(a,x);d=Math.floor(d/2);if(d)x=binaryMul(x,x);}return a;}
 for(red=3;;red+=2){if(binaryPower(2,N)===1&&[3,5,17,257,65537].every(p=>binaryPower(2,N/p)!==1))break;}
 const P=4294967296+red;
 function smallMul(x,y){let a=0;while(y){if(y&1)a^=x;y>>>=1;x*=2;if(x&Q)x^=65579;}return a;}
 const exp=new Uint16Array(2*M),log=new Int32Array(Q);log.fill(-1);let z=1;
 for(let j=0;j<M;j++){if(log[z]>=0)throw Error("short half-field cycle");exp[j]=exp[j+M]=z;log[z]=j;z=smallMul(z,3);}
 if(z!==1)throw Error("ground generator");const mul=(a,b)=>a&&b?exp[log[a]+log[b]]:0,sc=(a,l)=>a?exp[log[a]+l]:0;
 function trace(a){let t=0;for(let i=0;i<16;i++){t^=a;a=mul(a,a)}return t;}
 let eta=1;while(!trace(eta))++eta;
 function twoMul(x,y){let a=x&M,b=x>>>16,c=y&M,d=y>>>16,h=mul(a,c);return ((h^mul(eta,mul(b,d)))|((mul(a^b,c^d)^h)<<16))>>>0;}
 function twoPow(x,d){let a=1;while(d){if(d%2)a=twoMul(a,x);d=Math.floor(d/2);if(d)x=twoMul(x,x);}return a;}
 function ratio(u){let a=mul(u,u),l=M-log[a^u^eta];return (sc(a^eta,l)|(exp[l]<<16))>>>0;}
 let tau=0;for(let u=0;u<Q;u++){const t=ratio(u);if(t!==1&&twoPow(t,R)===1){tau=t;break;}}
 if(!tau)throw Error("torus generator");const te=new Uint32Array(R),tl=new Map();z=1;
 for(let j=0;j<R;j++){te[j]=z;tl.set(z,j);z=twoMul(z,tau);}
 if(z!==1||tl.size!==R)throw Error("torus order");
 const ac=new Uint32Array(Q/2),tc=new Uint32Array(Q/2);
 for(let u=0;u<Q;u+=2){
   let n=mul(u,u)^u^eta;ac[u/2]=log[n]*32768%M;tc[u/2]=tl.get(ratio(u))*32769%R;
   const t=te[tc[u/2]];if(sc(t&M,ac[u/2])!==u||sc(t>>>16,ac[u/2])!==1)throw Error("polar decomposition");
 }
 const hbase=binaryPower(2,R);let alpha=0;z=1;
 for(let j=0;j<M;j++){if((binaryPower(z,16)^binaryPower(z,5)^binaryPower(z,3)^z^1)===0){alpha=z;break;}z=binaryMul(z,hbase);}
 if(!alpha)throw Error("ground embedding");
 const em=new Uint32Array(Q),ow=new Uint32Array(Q),basis=[];z=1;
 for(let i=0;i<16;i++){basis.push(z);z=binaryMul(z,alpha);}
 for(let x=1;x<Q;x++){const k=31-Math.clz32(x&-x);em[x]=em[x&(x-1)]^basis[k];}
 const piv=new Uint32Array(32),pre=new Uint32Array(32);
 for(let k=0;k<32;k++){let v=(2**k^binaryMul(2**k,2**k))>>>0,u=2**k;while(v){const j=31-Math.clz32(v);if(!piv[j]){piv[j]=v;pre[j]=u;break;}v=(v^piv[j])>>>0;u=(u^pre[j])>>>0;}}
 let h=em[eta],omega=0;while(h){const j=31-Math.clz32(h);if(!piv[j])throw Error("Artin–Schreier basis");h=(h^piv[j])>>>0;omega=(omega^pre[j])>>>0;}
 if(((omega^binaryMul(omega,omega))>>>0)!==em[eta]||binaryPower(omega,Q)!==((omega^1)>>>0))throw Error("Artin–Schreier root");
 for(let x=0;x<Q;x++)ow[x]=binaryMul(em[x],omega);
 const physical=x=>(em[x&M]^ow[x>>>16])>>>0;
 return {Q,M,R,N,P,binaryMul,binaryPower,smallMul,mul,sc,exp,log,ac,tc,te,em,physical,eta,omega,alpha,tau};
}
function ground32(keys,start=0,end=keys.length){
const {Q,M,R,N,P,binaryMul,binaryPower,smallMul,mul,sc,exp,log,ac,tc,te,em,physical,eta,omega,alpha,tau}=field32();
  const cache=new Map();
  function ground(d){if(cache.has(d))return cache.get(d);const g0=new Int32Array(Q),g1=new Int32Array(Q);g0.fill(-1);g1.fill(-1);
    for(let x=0;x<Q;x+=2){let a=x?exp[(log[x]*d)%M]:0,b=exp[(log[x^1]*d)%M],y=a^b;
      if(g0[y]<0)g0[y]=x;else if(g1[y]<0)g1[y]=x;else throw Error("incorrect ground-qualifying input");}
    cache.set(d,[g0,g1]);return [g0,g1]}
  const ystamp=new Int32Array(Q),p0=new Float64Array(Q),p1=new Float64Array(Q);
  const wstamp=new Int32Array(Q),head=new Int16Array(Q),next=new Int16Array(Q/2),aval=new Uint16Array(Q/2);
  const rows=[],miss=[];let classes=0,edges=0,traceSuccess=0,edgeSuccess=0;
  for(let i=start;i<end;i++){
    const d=keys[i],s=d%M,t=d%R,epoch=i+1,[g0,g1]=ground(s);let win=null;
    function add(y,x){x=(x&~1)>>>0;if(ystamp[y]!==epoch){ystamp[y]=epoch;p0[y]=g0[y];p1[y]=g1[y]}
      if(p0[y]===x||p1[y]===x)throw Error("duplicate physical input pair");
      if(p0[y]<0){p0[y]=x;return}if(p1[y]<0){p1[y]=x;return}
      win=[y,p0[y],p1[y],x]}
    for(let j=0;j<Q/2&&!win;j++){
      ++classes;let u=j*2,tt=te[tc[j]*t%R],l=ac[j]*s%M,a=sc(tt&M,l),w=sc(tt>>>16,l);aval[j]=a;
      add(w,Q|u);
      if(win){++traceSuccess;break}
      if(wstamp[w]!==epoch){wstamp[w]=epoch;head[w]=-1}
      for(let k=head[w];k>=0&&!win;k=next[k]){
        const v=2*k;
        for(let flip=0;flip<2&&!win;flip++){
          ++edges;const delta=u^v^flip,bl=M-log[delta],b=exp[bl],lb=bl*s%M,
              y=sc(a^aval[k]^(flip?w:0),lb),lo=sc(u,bl);
          add(y,(b<<16)|lo);
          if(!win)add(y,(b<<16)|(lo^b));
        }
      }
      next[j]=head[w];head[w]=j;
      if(win)++edgeSuccess;
    }
    if(!win){miss.push([i,d]);continue}
    const [y,...ps]=win,g=em[y],xs=ps.map(v=>(physical(v)&~1)>>>0).sort((a,b)=>a-b);
    if(new Set(xs.flatMap(v=>[v,(v^1)>>>0])).size!==6||!xs.every(v=>((binaryPower(v,d)^binaryPower((v^1)>>>0,d))>>>0)===g))throw Error("packed original-field replay "+i);
    rows.push([i,d,g,...xs]);
  }
  return {start,end,eta,alpha,omega,tau,classes,edges,traceSuccess,edgeSuccess,rows,miss};
}
const [source,dest]=process.argv.slice(2);
if(!source||!dest)throw Error("usage: node generate.js negative-keys.txt output");
const keys=fs.readFileSync(source,"utf8").trim().split(/\s+/).map(Number);
if(keys.length!==16384)throw Error("unexpected candidate count");
const hit=ground32(keys);if(hit.miss.length)throw Error("missing ground collision");
if(hit.rows.length!==keys.length||!hit.rows.every((r,i)=>r[0]===i&&r[1]===keys[i]))throw Error("coverage gap");
fs.mkdirSync(dest,{recursive:true});
for(let s=0;s<8;s++){
    fs.writeFileSync(path.join(dest,"witnesses-"+s+".csv"),"exponent,target,x0,x1,x2\n"+hit.rows.filter(r=>r[0]%8===s).map(r=>r.slice(1).join(",")).join("\n")+"\n");
}
console.log(JSON.stringify({rows:hit.rows.length,trace:hit.traceSuccess,edge:hit.edgeSuccess,eta:hit.eta,alpha:hit.alpha,omega:hit.omega,tau:hit.tau}));
