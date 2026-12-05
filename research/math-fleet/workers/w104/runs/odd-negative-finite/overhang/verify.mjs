function independent(data){let count=0,inputs=0;for(const row of data){
 const n=2*row.m,Q=2**n,p=Q+row.low;function mul(a,b){let v=0;while(b){if(b&1)v^=a;b>>>=1;a*=2;if(a>=Q)a^=p}return v}
 function pow(a,d){let r=1;while(d){if(d&1)r=mul(r,a);d>>>=1;if(d)a=mul(a,a)}return r}
 const bins=new Uint32Array(Q);for(let x=0;x<Q;x+=2)bins[pow(x,row.d)^pow(x^1,row.d)]+=2;
 let h={},max=0;for(const v of bins){h[v]=(h[v]||0)+1;max=Math.max(max,v)}
 if(max!==row.uniformity||bins[row.output]!==max||JSON.stringify(h)!==JSON.stringify(row.distribution))throw Error('incorrect spectrum');count++;inputs+=Q;
 }return {rows:count,inputs};}
import {readFileSync} from 'node:fs';console.log(independent(JSON.parse(readFileSync(new URL('./overhang.json',import.meta.url),'utf8'))));
