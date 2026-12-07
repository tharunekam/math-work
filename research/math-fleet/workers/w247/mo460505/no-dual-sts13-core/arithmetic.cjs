'use strict';

function mod3(D,indices,target,certificate=false) {
  const n=target.length, words=Math.ceil(n/32), pivots=Array(n);
  function reduce(u,v,add) {
    for(let j=0;j<words;j++) while(u[j]|v[j]) {
      const z=u[j]|v[j],bit=z&-z,k=32*j+31-Math.clz32(bit),row=pivots[k],two=!!(v[j]&bit);
      if(!row) {if(add)pivots[k]=two?[v,u]:[u,v];return k;}
      const y=row[two?0:1],w=row[two?1:0];
      for(let l=j;l<words;l++) {
        const a=u[l], b=v[l], c=y[l], d=w[l],e=~(a|b),f=~(c|d);
        u[l]=(a&f)|(e&c)|(b&d);v[l]=(b&f)|(e&d)|(a&c);
      }
    }
    return -1;
  }
  for(const i of indices) {
    const u=new Uint32Array(words),v=new Uint32Array(words);
    for(const j of D.cols[i].coordinates) u[j>>5]|=1<<(j&31);
    reduce(u,v,true);
  }
  const u=new Uint32Array(words),v=new Uint32Array(words);
  for(let j=0;j<n;j++) {
    if(target[j]%3===1)u[j>>5]|=1<<(j&31);
    if(target[j]%3===2)v[j>>5]|=1<<(j&31);
  }
  const k=reduce(u,v,false),rank=pivots.filter(Boolean).length;
  if(!certificate||k<0)return{rank,k};
  const co=new Uint8Array(n);co[k]=1;
  for(let i=k-1;i>=0;i--) if(pivots[i]) {
    let s=0;
    for(let j=i+1;j<=k;j++)if(co[j]){
      const [a,b]=pivots[i];
      s+=co[j]*((a[j>>5]>>>(j&31)&1)+2*(b[j>>5]>>>(j&31)&1));
    }
    co[i]=(3-s%3)%3;
  }
  const pairing=co.reduce((s,w,j)=>s+w*target[j],0)%3;
  if(!pairing)throw Error('null target pairing');
  return{rank,k,co:Array.from(co,x=>x*pairing%3)};
}

function prime(D,indices,target,p) {
  const n=target.length,base=Array(n);
  function inv(x){for(let i=1;i<p;i++)if(i*x%p===1)return i;throw Error('inverse');}
  function reduce(v,add){
    for(let i=0;i<n;i++)if(v[i]){
      const row=base[i],x=v[i];
      if(!row){if(add){const h=inv(x);for(let j=i;j<n;j++)v[j]=v[j]*h%p;base[i]=v;}return i;}
      for(let j=i;j<n;j++)v[j]=(v[j]+(p-x)*row[j])%p;
    }
    return -1;
  }
  for(const i of indices){const a=new Uint8Array(n);for(const j of D.cols[i].coordinates)a[j]=1;reduce(a,true);}
  const k=reduce(Uint8Array.from(target,x=>x%p),false),rank=base.filter(Boolean).length;
  if(k<0)return{rank,k};
  const co=new Uint8Array(n);co[k]=1;
  for(let i=k-1;i>=0;i--) if(base[i]){
    let s=0;for(let j=i+1;j<=k;j++)s+=base[i][j]*co[j];
    co[i]=(p-s%p)%p;
  }
  const h=inv(co.reduce((s,w,j)=>s+w*target[j],0)%p);
  return {rank,k,co:Array.from(co,x=>x*h%p)};
}

function profile(k){return[Math.floor(k/484),Math.floor(k/22)%22,k%22];}

function permitted(D,k){const p=profile(k);return D.cols.flatMap((r,i)=>r.restrictions.every((v,j)=>v<0||D.factors[p[j]][v]>0)?[i]:[]);}

function target(D,k){const t=profile(k);return D.pairLocal.map(e=>e?12*D.factors[t[e[0]]][e[1]]:4);}

function allRanks(D) {
  const pass=[], ranks={};
  for(let k=0;k<10648;k++){const idx=permitted(D,k),t=target(D,k),r=mod3(D,idx,t);
    ranks[r.rank]=(ranks[r.rank]||0)+1;
    if(r.k<0){const q=prime(D,idx,t,5);if(q.k<0)throw Error('surviving physical endpoint '+k);
      pass.push({k,profile:profile(k),admissible:idx.length,rank3:r.rank,rank5:q.rank,coefficients:q.co});}
  }
  return{cases:10648,pass,ranks};
}

module.exports={mod3,prime,profile,permitted,target,allRanks};
