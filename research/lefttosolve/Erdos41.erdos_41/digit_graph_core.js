"use strict";

function checkCore(mask) {
  const n = 4, degree = [], active = Array(2*n).fill(true);
  const neighbors = Array.from({length:2*n},()=>[]);
  for (let i=0;i<n;i++) for (let j=0;j<n;j++) if (mask & (1 << (n*i+j))) {
    neighbors[i].push(n+j);
    neighbors[n+j].push(i);
  }
  for (const list of neighbors) degree.push(list.length);
  const original = degree.slice(0,n).reduce((a,b)=>a+b,0);
  const remove = degree.flatMap((d,v)=>d<=1 ? [v] : []);
  for (let k=0;k<remove.length;k++) {
    const v=remove[k];
    if (!active[v] || degree[v]>1) continue;
    active[v]=false;
    for (const w of neighbors[v]) if (active[w]) {
      if (--degree[w]===1) remove.push(w);
    }
  }
  const U=active.slice(0,n).filter(Boolean).length;
  const V=active.slice(n).filter(Boolean).length;
  const F=degree.slice(0,n).reduce((a,d,i)=>a+(active[i]?d:0),0);
  if (F*(F-U)*(F-V)>U*V*(U*V-F)) throw Error("Degree-core inequality: "+mask);
  if ((original-2*n)**3>(n*n)**2) throw Error("Excess inequality: "+mask);
  return [U,V,F];
}

function audit() {
  const n=4,h=3,radix=h+1;
  const sites=Array.from({length:n*n},(_,i)=>radix**Math.floor(i/n)+radix**(n+i%n));
  const bad=new Uint8Array(1<<(n*n)), sums=new Map();
  for (let i=0;i<sites.length;i++) for (let j=i;j<sites.length;j++) {
    for (let k=j;k<sites.length;k++) {
      const value=sites[i]+sites[j]+sites[k], support=(1<<i)|(1<<j)|(1<<k);
      const earlier=sums.get(value)||[];
      for (const other of earlier) bad[support|other]=1;
      earlier.push(support);
      sums.set(value,earlier);
    }
  }
  for (let bit=1;bit<bad.length;bit*=2) for (let m=bit;m<bad.length;m++) {
    if (m&bit) bad[m]|=bad[m^bit];
  }
  let accepted=0;
  const cores={};
  for (let m=0;m<bad.length;m++) if (!bad[m]) {
    const type=checkCore(m).join(",");
    cores[type]=(cores[type]||0)+1;
    accepted++;
  }
  return {universe:bad.length,accepted,coreTypes:cores};
}
console.log(JSON.stringify(audit(),null,2));
