import { compactSupports, field, period } from './nine-unrestricted-fibers.mjs';
import { factor } from './complete-three-fibers.mjs';

export function originalClasses(abc, extraModuli=[]) {
  const kernels=abc.map(v=>factor(v).reduce((n,[p,e])=>e%2?n*BigInt(p):n,1n));
  return compactSupports(abc,extraModuli).rows.map(ds=>{
    const radicands=[[0,1],[0,2],[1,2]].map(([i,j])=>field(field(kernels[i],kernels[j]),ds[3-i-j]));
    return {X:abc,ds,D:radicands.map(String)};
  });
}

export function periodRanks(row,cap,cache) {
  return row.D.map(v=>{
    const key=v+'/'+cap;
    if(!cache.has(key)) cache.set(key,period(BigInt(v),cap));
    return cache.get(key);
  });
}
