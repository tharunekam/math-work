#!/usr/bin/env node
"use strict";
const fs=require("node:fs"), path=require("node:path");
function groundCensus26(keys, start=0, end=keys.length) {
  const Q=8192, M=8191, R=8193, N=67108863, P=67108935;
  function binaryMul(x,y){let a=0;while(y){if(y&1)a^=x;y>>>=1;x<<=1;if(x&67108864)x^=P}return a}
  function binaryPower(x,d){let a=1;while(d){if(d&1)a=binaryMul(a,x);d>>>=1;x=binaryMul(x,x)}return a}
  function smallMul(x,y){let a=0;while(y){if(y&1)a^=x;y>>>=1;x<<=1;if(x&Q)x^=8219}return a}
  const exp=new Int16Array(2*M),log=new Int16Array(Q);log.fill(-1);let z=1;
  for(let j=0;j<M;j++){if(log[z]>=0)throw Error("short half-field cycle");exp[j]=exp[j+M]=z;log[z]=j;z=smallMul(z,2)}
  if(z!==1)throw Error("half field generator");
  const mul=(a,b)=>a&&b?exp[log[a]+log[b]]:0;
  const sc=(a,l)=>a?exp[log[a]+l]:0;
  function twoMul(x,y){let a=x&M,b=x>>>13,c=y&M,d=y>>>13,h=mul(a,c);return (h^mul(b,d))|((mul(a^b,c^d)^h)<<13)}
  function twoPow(x,d){let a=1;while(d){if(d&1)a=twoMul(a,x);d>>>=1;x=twoMul(x,x)}return a}
  function ratio(u){let a=mul(u,u),l=M-log[a^u^1];return sc(a^1,l)|(exp[l]<<13)}
  let tau=0;
  for(let u=0;u<Q;u++){let t=ratio(u);if(twoPow(t,R)===1&&twoPow(t,R/3)!==1&&twoPow(t,R/2731)!==1){tau=t;break}}
  if(!tau)throw Error("torus generator");
  const te=new Int32Array(R),tl=new Map();z=1;for(let j=0;j<R;j++){te[j]=z;tl.set(z,j);z=twoMul(z,tau)}
  if(z!==1||tl.size!==R)throw Error("torus order");
  const ac=new Int16Array(Q/2),tc=new Int16Array(Q/2);
  for(let u=0;u<Q;u+=2){let n=mul(u,u)^u^1;ac[u/2]=log[n]*4096%M;tc[u/2]=tl.get(ratio(u))*4097%R;
    const t=te[tc[u/2]],a=sc(t&M,ac[u/2]),b=sc(t>>>13,ac[u/2]);if(a!==u||b!==1)throw Error("CRT split");}
  const hbase=binaryPower(2,R);let alpha=0;z=1;
  for(let i=0;i<M;++i){if((binaryPower(z,13)^binaryPower(z,4)^binaryPower(z,3)^z^1)===0){alpha=z;break}z=binaryMul(z,hbase);}
  if(!alpha)throw Error("missing subfield embedding");
  const omega=binaryPower(2,N/3);if((binaryMul(omega,omega)^omega^1)!==0)throw Error("missing omega");
  const em=new Int32Array(Q),ow=new Int32Array(Q),bas=[];z=1;
  for(let k=0;k<13;++k){bas.push(z);z=binaryMul(z,alpha)}
  for(let x=1;x<Q;x++){const b=31-Math.clz32(x&-x);em[x]=em[x&(x-1)]^bas[b];ow[x]=binaryMul(em[x],omega)}
  const physical=x=>em[x&M]^ow[x>>>13];
  const cache=new Map();
  function ground(d){if(cache.has(d))return cache.get(d);const g0=new Int16Array(Q),g1=new Int16Array(Q);g0.fill(-1);g1.fill(-1);
    for(let x=0;x<Q;x+=2){let a=x?exp[(log[x]*d)%M]:0,b=exp[(log[x^1]*d)%M],y=a^b;
      if(g0[y]<0)g0[y]=x;else if(g1[y]<0)g1[y]=x;else throw Error("incorrect ground-qualifying input");}
    cache.set(d,[g0,g1]);return [g0,g1]}
  const ystamp=new Int32Array(Q),p0=new Int32Array(Q),p1=new Int32Array(Q);
  const wstamp=new Int32Array(Q),head=new Int16Array(Q),next=new Int16Array(Q/2),aval=new Int16Array(Q/2);
  const rows=[],miss=[];let classes=0,edges=0,traceSuccess=0,edgeSuccess=0;
  for(let i=start;i<end;i++){
    const d=keys[i],s=d%M,t=d%R,epoch=i+1,[g0,g1]=ground(s);let win=null;
    function add(y,x){x&=~1;if(ystamp[y]!==epoch){ystamp[y]=epoch;p0[y]=g0[y];p1[y]=g1[y]}
      if(p0[y]===x||p1[y]===x)throw Error("duplicate physical input pair");
      if(p0[y]<0){p0[y]=x;return}if(p1[y]<0){p1[y]=x;return}
      win=[y,p0[y],p1[y],x]}
    for(let j=0;j<Q/2&&!win;j++){
      ++classes;let u=j*2,tt=te[tc[j]*t%R],l=ac[j]*s%M,a=sc(tt&M,l),w=sc(tt>>>13,l);aval[j]=a;
      add(w,Q|u);
      if(win){++traceSuccess;break}
      if(wstamp[w]!==epoch){wstamp[w]=epoch;head[w]=-1}
      for(let k=head[w];k>=0&&!win;k=next[k]){
        const v=2*k;
        for(let flip=0;flip<2&&!win;flip++){
          ++edges;const delta=u^v^flip,bl=M-log[delta],b=exp[bl],lb=bl*s%M,
              y=sc(a^aval[k]^(flip?w:0),lb),lo=sc(u,bl);
          add(y,(b<<13)|lo);
          if(!win)add(y,(b<<13)|(lo^b));
        }
      }
      next[j]=head[w];head[w]=j;
      if(win)++edgeSuccess;
    }
    if(!win){miss.push([i,d]);continue}
    const [y,...ps]=win,g=em[y],xs=ps.map(v=>physical(v)&~1).sort((a,b)=>a-b);
    if(new Set(xs.flatMap(v=>[v,v^1])).size!==6||!xs.every(v=>(binaryPower(v,d)^binaryPower(v^1,d))===g))throw Error("packed original-field replay "+i);
    rows.push([i,d,g,...xs]);
  }
  return {start,end,alpha,omega,tau,classes,edges,traceSuccess,edgeSuccess,rows,miss};
}

function nongroundCensus26(inputs, limit, offset=0) {
  const Q=8192, M=8191, R=8193, N=67108863, P=67108935;
  function binaryMul(x,y){let a=0;while(y){if(y&1)a^=x;y>>>=1;x<<=1;if(x&67108864)x^=P}return a}
  function binaryPower(x,d){let a=1;while(d){if(d&1)a=binaryMul(a,x);d>>>=1;x=binaryMul(x,x)}return a}
  function smallMul(x,y){let a=0;while(y){if(y&1)a^=x;y>>>=1;x<<=1;if(x&Q)x^=8219}return a}
  const exp=new Int16Array(2*M),log=new Int16Array(Q);log.fill(-1);let z=1;
  for(let j=0;j<M;j++){if(log[z]>=0)throw Error("short half-field cycle");exp[j]=exp[j+M]=z;log[z]=j;z=smallMul(z,2)}
  if(z!==1)throw Error("half field generator");
  const mul=(a,b)=>a&&b?exp[log[a]+log[b]]:0;
  const sc=(a,l)=>a?exp[log[a]+l]:0;
  function twoMul(x,y){let a=x&M,b=x>>>13,c=y&M,d=y>>>13,h=mul(a,c);return (h^mul(b,d))|((mul(a^b,c^d)^h)<<13)}
  function twoPow(x,d){let a=1;while(d){if(d&1)a=twoMul(a,x);d>>>=1;x=twoMul(x,x)}return a}
  function ratio(u){let a=mul(u,u),l=M-log[a^u^1];return sc(a^1,l)|(exp[l]<<13)}
  let tau=0;
  for(let u=0;u<Q;u++){let t=ratio(u);if(twoPow(t,R)===1&&twoPow(t,R/3)!==1&&twoPow(t,R/2731)!==1){tau=t;break}}
  if(!tau)throw Error("torus generator");
  const te=new Int32Array(R),tl=new Map();z=1;for(let j=0;j<R;j++){te[j]=z;tl.set(z,j);z=twoMul(z,tau)}
  if(z!==1||tl.size!==R)throw Error("torus order");
  const ac=new Int16Array(Q/2),tc=new Int16Array(Q/2);
  for(let u=0;u<Q;u+=2){let n=mul(u,u)^u^1;ac[u/2]=log[n]*4096%M;tc[u/2]=tl.get(ratio(u))*4097%R;
    const t=te[tc[u/2]],a=sc(t&M,ac[u/2]),b=sc(t>>>13,ac[u/2]);if(a!==u||b!==1)throw Error("CRT split");}
  const hbase=binaryPower(2,R);let alpha=0;z=1;
  for(let i=0;i<M;++i){if((binaryPower(z,13)^binaryPower(z,4)^binaryPower(z,3)^z^1)===0){alpha=z;break}z=binaryMul(z,hbase);}
  if(!alpha)throw Error("missing subfield embedding");
  const omega=binaryPower(2,N/3);if((binaryMul(omega,omega)^omega^1)!==0)throw Error("missing omega");
  const em=new Int32Array(Q),ow=new Int32Array(Q),bas=[];z=1;
  for(let k=0;k<13;++k){bas.push(z);z=binaryMul(z,alpha)}
  for(let x=1;x<Q;x++){const b=31-Math.clz32(x&-x);em[x]=em[x&(x-1)]^bas[b];ow[x]=binaryMul(em[x],omega)}
  const physical=x=>em[x&M]^ow[x>>>13];
  const rowStamp=new Int32Array(1<<20),outputKey=new Int32Array(1<<20),first=new Int32Array(1<<20),second=new Int32Array(1<<20);
  const aa=new Int16Array(Q/2),ww=new Int16Array(Q/2);const rows=[],missing=[];let quartets=0;
  const hash=(y)=>Math.imul(y,0x9e3779b1)>>>12;
  for(let index=0;index<inputs.length;index++){
    const [i,d]=inputs[index],epoch=index+1,s=d%M,t=d%R;
    for(let j=0;j<Q/2;j++){let v=te[tc[j]*t%R],l=ac[j]*s%M;aa[j]=sc(v&M,l);ww[j]=sc(v>>>13,l);}
    let win=null,matched=0;
    for(let trace=0;trace<Math.min(M-1,Math.ceil(limit/2048))&&!win;trace++){
      const l=((trace+offset)%(M-1))+1,b=exp[l],step=exp[M-l],bpow=l*s%M;
      for(let u=0;u<Q&&!win;u+=2){
        let v=u^step;
        if(u>(v&~1))continue;
        ++matched;++quartets;
        const a=aa[u>>>1]^aa[v>>>1]^(v&1?ww[v>>>1]:0),w=ww[u>>>1]^ww[v>>>1];
        if(!w)continue;
        const yw=sc(w,bpow);let ya=sc(a,bpow),x=sc(u,l);
        if((ya^yw)<ya){ya^=yw;x^=b;}
        x=((b<<13)|x)&~1;let y=ya|(yw<<13),k=hash(y);
        for(;;k=(k+1)&((1<<20)-1)){
          if(rowStamp[k]!==epoch){rowStamp[k]=epoch;outputKey[k]=y;first[k]=x;second[k]=-1;break;}
          if(outputKey[k]!==y)continue;
          if(first[k]===x||second[k]===x)throw Error("duplicate aligned quartet");
          if(second[k]<0){second[k]=x;break;}
          win=[y,first[k],second[k],x];break;
        }
      }
    }
    if(!win){missing.push([i,d]);continue;}
    let [y,...pts]=win;y=physical(y);
    const xs=pts.map(v=>physical(v)&~1).sort((a,b)=>a-b);
    if(new Set(xs.flatMap(v=>[v,v^1])).size!==6||!xs.every(v=>(binaryPower(v,d)^binaryPower(v^1,d))===y))throw Error("incorrect original inputs "+i);
    rows.push([i,d,y,...xs]);
  }
  return {offset,limit,quartets,rows,missing};
}
const [keysPath,output]=process.argv.slice(2);
if(!keysPath||!output)throw Error("usage: node generate.js negative-keys.txt output-folder");
const keys=fs.readFileSync(keysPath,"utf8").trim().split(/\s+/).map(Number);
if(keys.length!==39573)throw Error("unexpected candidate count");
const ground=groundCensus26(keys);
const other=nongroundCensus26(ground.miss,524288);
if(other.missing.length)throw Error("unresolved physical classes "+JSON.stringify(other.missing));
const rows=ground.rows.concat(other.rows).sort((a,b)=>a[0]-b[0]);
if(rows.length!==keys.length||!rows.every((row,i)=>row[0]===i&&row[1]===keys[i]))throw Error("coverage gap");
fs.mkdirSync(output,{recursive:true});
for(let s=0;s<8;s++){
  const body="exponent,target,x0,x1,x2\n"+rows.filter(r=>r[0]%8===s).map(r=>r.slice(1).join(",")).join("\n")+"\n";
  fs.writeFileSync(path.join(output,"witnesses-"+s+".csv"),body);
}
console.log(JSON.stringify({ground:ground.rows.length,nonground:other.rows.length,groundProjectionClasses:ground.classes,
  groundProjectionEdges:ground.edges,nongroundQuartets:other.quartets,alpha:ground.alpha,omega:ground.omega,tau:ground.tau}));
