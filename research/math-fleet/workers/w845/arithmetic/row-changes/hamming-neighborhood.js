"use strict";
function subsetProduct(rows,exclude,N){
  let a=Array(N+1).fill(0);a[0]=1;
  for(let k=1;k<=9;k++)if(!(exclude>>(k-1)&1)){
    const v=a.slice(),r=rows[k-1];
    for(let j=1;j<=r.length&&j*k<=N;j++)for(let t=k*j;t<=N;t++)v[t]+=(r[j-1]==="+"?1:-1)*a[t-k*j];
    a=v;
  }
  return a;
}
function search(seed,weight=5,N=136,{minRows=4,firstLimit=68,firstMin=1}={}){
  if(weight<1||weight>12||N>136||N<2)throw Error("Unsupported horizon or Hamming weight.");
  seed=seed.map((w,i)=>w.slice(0,Math.floor((N-1)/(i+1))));
  const fresh=Array.from({length:9},(_,i)=>i+1).filter(k=>N%k===0);
  const parts=Array(N+1).fill(0);parts[0]=1;for(let k=1;k<=9;k++)for(let t=k;t<=N;t++)parts[t]+=parts[t-k];
  const ev=[];for(let t=1;t<N;t++)if(parts[t]%2===0)ev.push(t);
  const prods=Array.from({length:512},(_,m)=>subsetProduct(seed,m,N));
  const cols=[];
  for(let q=1;q<N;q++)for(let k=1;k<=9;k++)if(q%k===0){
    const bit=1<<(k-1),j=q/k;let syn=0n;
    for(let e=0;e<ev.length;e++)if(ev[e]>=q&&(prods[bit][ev[e]-q]&1))syn|=1n<<BigInt(e);
    cols.push({q,k,bit,j,delta:seed[k-1][j-1]==="+"?-2:2,syn});
  }
  // The filtering hash is linear. Every hit is rechecked with the full syndrome.
  const hashBits=[];let state=3418726689;
  for(let e=0;e<ev.length;e++){state^=state<<13;state^=state>>>17;state^=state<<5;hashBits.push(state);}
  for(const c of cols){let h=0;for(let e=0;e<ev.length;e++)if(c.syn>>BigInt(e)&1n)h^=hashBits[e];c.h=h;}
  const M=cols.length, suffix=weight>=6?3:Math.min(weight,2),leading=weight-suffix,tab=new Map();
  function put(h,code){let a=tab.get(h);if(!a){a=[];tab.set(h,a);}a.push(code);}
  let heads,nexts,codes;
  if(suffix===3){
    const count=M*(M-1)*(M-2)/6;
    heads=new Int32Array(1<<23);nexts=new Int32Array(count+1);codes=new Uint32Array(count+1);
    let n=0;for(let i=0;i<M;i++)for(let j=i+1;j<M;j++){const h=cols[i].h^cols[j].h;
      for(let k=j+1;k<M;k++){const b=(h^cols[k].h)&(heads.length-1);++n;nexts[n]=heads[b];heads[b]=n;codes[n]=(i<<18)|(j<<9)|k;}}
  }else if(suffix===1){for(let i=0;i<M;i++)put(cols[i].h,i);}else{
    for(let i=0;i<M;i++)for(let j=i+1;j<M;j++)put(cols[i].h^cols[j].h,i*M+j);
  }
  const ids=[];let normalized=0,syndromes=0,integerChecks=0,flat135=0,totalProbes=0,hit=null;
  function replay(){
    integerChecks++;const terms=[{m:0,q:0,d:1}];for(const i of ids){const c=cols[i],len=terms.length;
      for(let j=0;j<len;j++){const t=terms[j];if(!(t.m&c.bit)&&t.q+c.q<=N)terms.push({m:t.m|c.bit,q:t.q+c.q,d:t.d*c.delta});}}
    function cf(t){let v=0;for(let j=0;j<terms.length;j++){const a=terms[j];if(a.q<=t)v+=a.d*prods[a.m][t-a.q];}return v;}
    const end=cf(N);if(Math.abs(end)>fresh.length+1)return;
    for(let n=cols[ids[0]].q;n<N;n++)if(Math.abs(cf(n))>1)return;
    flat135++;const rows=seed.slice();for(const i of ids){const c=cols[i],w=rows[c.k-1],j=c.j-1;rows[c.k-1]=w.slice(0,j)+(w[j]==="+"?"-":"+")+w.slice(j+1);}
    for(let mask=0;mask<2**fresh.length;mask++){const x=rows.slice();fresh.forEach((k,i)=>x[k-1]+=(mask>>i&1)?"-":"+");const v=subsetProduct(x,0,N);if(v.every(z=>Math.abs(z)<=1)){hit={rows:x,coefficients:v};return;}}
    throw Error("terminal interval mismatch");
  }
  const prefixTerms=[{m:0,q:0,d:1}];
  function firstBroken(start){
    for(let t=start;t<N;t++){
      let x=0;for(const u of prefixTerms)if(u.q<=t)x+=u.d*prods[u.m][t-u.q];
      if(Math.abs(x)>1)return t;
    }
    return N;
  }
  function go(next,depth,h,z,last=N){
    if(hit)return;
    if(depth<leading){
      for(let i=next;i<=M-weight+depth;i++){
        const c=cols[i];if(depth===0&&c.q<firstMin)continue;
        if(c.q>last||(depth===0&&c.q>firstLimit))break;
        const base=prefixTerms.length;
        for(let j=0;j<base;j++){const u=prefixTerms[j];if(!(u.m&c.bit)&&u.q+c.q<=N)
          prefixTerms.push({m:u.m|c.bit,q:u.q+c.q,d:u.d*c.delta});}
        ids.push(i);go(i+1,depth+1,h^c.h,z^c.syn,firstBroken(c.q));ids.pop();prefixTerms.length=base;if(hit)return;
      }
      return;
    }
    totalProbes++;
    function test(i,j,k){
      if(i<next||cols[i].q>last||(!ids.length&&(cols[i].q>firstLimit||cols[i].q<firstMin)))return;
      if((h^cols[i].h^(j>=0?cols[j].h:0)^(k>=0?cols[k].h:0))!==0)return;
      if((z^cols[i].syn^(j>=0?cols[j].syn:0n)^(k>=0?cols[k].syn:0n))!==0n)return;
      syndromes++;ids.push(i);if(j>=0)ids.push(j);if(k>=0)ids.push(k);
      const rows=new Set(ids.map(t=>cols[t].k));if(rows.size>=minRows){normalized++;replay();}
      ids.splice(ids.length-suffix,suffix);
    }
    if(suffix===3){
      for(let n=heads[h&(heads.length-1)];n;n=nexts[n]){const v=codes[n];test(v>>>18,(v>>>9)&511,v&511);if(hit)return;}
    }else{
      const bucket=tab.get(h);if(!bucket)return;
      for(const v of bucket){if(suffix===1)test(v,-1,-1);else test(Math.floor(v/M),v%M,-1);if(hit)return;}
    }
  }
  let targetSyndrome=0n,targetHash=0;
  for(let e=0;e<ev.length;e++)if((prods[0][ev[e]]/2)&1){targetSyndrome|=1n<<BigInt(e);targetHash^=hashBits[e];}
  go(0,0,targetHash,targetSyndrome,firstBroken(1));return {weight,N,minRows,firstMin,firstLimit,positions:M,evenConstraints:ev.length,probes:totalProbes,syndromeSupports:syndromes,atLeastFourRows:normalized,integerChecks,flat135WithAdmissibleEnd:flat135,hit};
}
module.exports={search,subsetProduct};