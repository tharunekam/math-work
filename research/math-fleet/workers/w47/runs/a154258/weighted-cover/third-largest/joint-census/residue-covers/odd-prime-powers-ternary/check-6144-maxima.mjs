function dyadicMask(p,side,d=1024,bins=64){
 p=BigInt(p);const period=6*d,F=[0n,1n];for(let n=2;n<period;n++)F.push((F[n-2]+F[n-1])%p);
 const phases=side===0?[[0,2],[2,0],[0,4],[4,0]]:[[2,2],[2,4],[4,2],[4,4]];
 function histogram(phase,square){const v=new Map;for(let i=0;i<d;i++){const f=F[phase+6*i],x=square?f*f%p:f;v.set(x,(v.get(x)||0)+1);}return [...v].sort(([a],[b])=>a<b?-1:a>b?1:0);}
 const grids=phases.map(([s,t])=>[histogram(s,false),histogram(t,true)]);
 function lower(A,t){let l=0,r=A.length;while(l<r){const m=(l+r)>>1;if(A[m][0]<t)l=m+1;else r=m;}return l;}
 let maximum=0,arg=0n,cells=0,distinct=0,squares=0,ties=0;
 for(let b=0;b<bins;b++){const l=p*BigInt(b)/BigInt(bins),u=p*BigInt(b+1)/BigInt(bins),counts=new Map;
   for(const [X,Y] of grids)for(const [x,w] of X)for(const k of [0n,p]){
    const lo=lower(Y,l+k-x),hi=lower(Y,u+k-x);for(let j=lo;j<hi;j++){const [y,v]=Y[j],z=x+y-k;counts.set(z,(counts.get(z)||0)+v*w);}
   }
   distinct+=counts.size;for(const [z,n] of counts){cells+=n;squares+=n*n;if(n===maximum){ties++;if(z<arg)arg=z;}else if(n>maximum){maximum=n;arg=z;ties=1;}}
 }
 if(cells!==4*d*d)throw Error('total');return {p:String(p),parity:side,cells,distinct,maximum,least_residue:String(arg),maximizers:ties,sum_square_counts:squares};
}
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const read=f=>JSON.parse(readFileSync(new URL(f,import.meta.url),'utf8'));
const input=read('fixed-6144-8748.json').periods['6144'].primes;const expect=read('exact-6144-maxima.json');
const results=input.flatMap(p=>[0,1].map(b=>dyadicMask(p,b)));assert.deepEqual(results,expect);console.log('true period 6144 exact peak masses', [0,1].map(b=>results.filter(v=>v.parity===b).reduce((s,v)=>s+v.maximum,0)));
