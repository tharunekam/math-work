import assert from 'node:assert/strict';

function mixedCore(side, required, maxNodes=15000, maxMillis=90000) {
 const q=7;
 const K=54, small=[29,211,13,421], regular=[17,19,53,109,2269,3079,4373,5779,19441,62650261];
 const seeds=side?[[2,2],[2,4],[4,2],[4,4]]:[[0,2],[2,0],[0,4],[4,0]];
 const phases=[];for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(const [a,b] of seeds)phases.push([(a+3*u)%6,(b+3*v)%6]);
 function fib(p,width){const f=[0,1];for(let i=2;i<6*width;i++)f.push((f[i-1]+f[i-2])%p);return f;}
 const slices=new Uint8Array(16*K*K);let zz=0;
 for(let t=0;t<16;t++)for(let i=0;i<K;i++)for(let j=0;j<K;j++)slices[zz++]=4*t+2*(i%2)+(j%2);
 const reg=regular.map(p=>{const f=fib(p,K),col=new Uint32Array(slices.length),labels=new Map;let k=0;
  for(let [a,b] of phases)for(let i=0;i<K;i++)for(let j=0;j<K;j++){const y=BigInt(f[b+6*j]),n=Number((BigInt(f[a+6*i])+y*y)%BigInt(p));if(!labels.has(n))labels.set(n,labels.size);col[k++]=labels.get(n);}
  return {p,col,width:labels.size};});
 const newcols=small.map(p=>{const f=fib(p,2*q),hs=new Map;
  for(let t=0;t<16;t++)for(let b1=0;b1<2;b1++)for(let b2=0;b2<2;b2++){
   const [a,b]=phases[t],cl=4*t+2*b1+b2;
   for(let i=0;i<q;i++)for(let j=0;j<q;j++){const y=f[b+6*(b2+2*j)],z=(f[a+6*(b1+2*i)]+y*y)%p;
    if(!hs.has(z))hs.set(z,new Uint8Array(64));hs.get(z)[cl]++;}
  }
  return {p,hs:[...hs.values()]};
 });
 function caps(bin){return newcols.map(col=>{let max=0;for(const h of col.hs){let n=0;for(let v=0;v<64;v++)n+=h[v]*bin[v];if(n>max)max=n;}return max;});}
 const allIds=Uint32Array.from({length:16*K*K},(_,i)=>i),initBins=new Uint16Array(64);for(const g of slices)initBins[g]++;
 const old=caps(initBins),W=q*q, denominator=allIds.length*W;let nodes=0,start=Date.now(),floor=Infinity,assign=null;
 function solve(ids,rem,depth,history){
  if(++nodes>maxNodes||Date.now()-start>maxMillis)return null;
  const n=ids.length,bins=new Uint16Array(64);for(const j of ids)bins[slices[j]]++;
  const qc=caps(bins),qSum=qc.reduce((a,b)=>a+b,0),available=n*W-qSum;
  if(!rem.length){if(available<=required){assign={available,n,history,qc};return false;}floor=Math.min(floor,available);return true;}
  let additional=0;const choices=[];
  for(const r of rem){let m=0;const freq=new Uint32Array(r.width);for(const i of ids){const k=++freq[r.col[i]];if(k>m)m=k;}additional+=m;choices.push({r,freq,m});}
  const baseline=available-W*additional;
  if(baseline>required){floor=Math.min(floor,baseline);return true;}
  for(const c of choices){
   c.cut=c.m+Math.ceil((baseline-required)/W);
   let count=0;for(const f of c.freq)if(f>=c.cut&&f>0)count++;
   c.score=c.cut<=0?1e8+c.freq.length+(1-c.m/n):count+1/(1+c.m);
  }
  choices.sort((a,b)=>a.score-b.score);const c=choices[0],remaining=rem.filter(r=>r!==c.r);
  const labels=[];for(let j=0;j<c.freq.length;j++)if(c.freq[j]>=c.cut&&c.freq[j]>0)labels.push(j);
  labels.sort((a,b)=>c.freq[b]-c.freq[a]);
  // If a zero-population target is also dangerous, its assignment keeps every surviving cell.
  if(c.cut<=0)labels.push(-1);
  for(const j of labels){const next=j<0?ids:new Uint32Array(n-c.freq[j]);if(j>=0){let t=0;for(const i of ids)if(c.r.col[i]!==j)next[t++]=i;}
   const z=solve(next,remaining,depth+1,[...history,[c.r.p,j]]);if(z!==true)return z;
  }return true;
 }
 const ok=solve(allIds,reg,0,[]);return {ok,required,old,denominator,nodes,floor,assign,elapsed:Date.now()-start};
}

function gcd(x, y) {
    while (y) [x,y] = [y,x%y];
    return x;
}
function pairDivisor(period) {
    let x=0n, y=1n;
    for (let i=0; i<period; i++) [x,y]=[y,x+y];
    return gcd(x,y-1n);
}
for (const [T,prime] of [[14,29],[28,13],[42,211],[84,421]]) {
    let remaining=pairDivisor(T);
    for (const p of [2,3,7]) {
        if (T%p) continue;
        const lower=pairDivisor(T/p);
        let g;
        while ((g=gcd(remaining,lower))>1n) remaining/=g;
    }
    assert.equal(remaining,BigInt(prime));
    for (let d=2;d*d<=prime;d++) assert(prime%d);
}
export const jointThresholds = [1194620,1252420];
export function checkJointCore() {
    return jointThresholds.map((threshold, side)=>{
        const r=mixedCore(side,threshold,20000,Infinity);
        assert.equal(r.ok,true);
        return {side,required:threshold,guaranteed:threshold+1,
          denominator:r.denominator,single_column_populations:r.old,nodes:r.nodes,
          minimum_terminal_lower_bound:r.floor};
    });
}
