import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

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
 const anchor = 13, others = [29,211,421], slices7=[];
 const values=Object.fromEntries([anchor,...others].map(p=>[p,fib(p,2*q)]));
 for(let t=0;t<16;t++)for(let b1=0;b1<2;b1++)for(let b2=0;b2<2;b2++){
   const [a,b]=phases[t],cl=4*t+2*b1+b2;
   for(let i=0;i<q;i++)for(let j=0;j<q;j++){
     const val=p=>{const f=values[p],y=f[b+6*(b2+2*j)];return (f[a+6*(b1+2*i)]+y*y)%p;};
     slices7.push([cl,val(anchor),...others.map(val)]);
   }
 }
 const conditional=[];
 function sparse(v){const z=[];for(let i=0;i<64;i++)if(v[i])z.push(i,v[i]);return z;}
 function weight(v,bin){let s=0;for(let i=0;i<v.length;i+=2)s+=v[i+1]*bin[v[i]];return s;}
 for(let r=0;r<anchor;r++){
   const counts=new Uint8Array(64),groups=others.map(()=>new Map());
   for(const cell of slices7){
     const [cl,hit]=cell;
     if(hit===r){counts[cl]++;continue;}
     for(let f=0;f<others.length;f++){
       const z=cell[2+f],column=groups[f];if(!column.has(z))column.set(z,new Uint8Array(64));
       column.get(z)[cl]++;
     }
   }
   conditional.push([sparse(counts),groups.map(col=>[...col.values()].map(sparse))]);
 }
 function caps(bin){
   let best=0;
   for(const [anchorCounts,groups] of conditional){
     let hits=weight(anchorCounts,bin);
     for(const other of groups){
       let largest=0;for(const row of other){const n=weight(row,bin);if(n>largest)largest=n;}
       hits+=largest;
     }
     if(hits>best)best=hits;
   }
   return [best];
 }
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


const expected=JSON.parse(readFileSync(new URL('seven-conditioned-core.json',import.meta.url),'utf8'));
export function checkConditionedCore(){
  return expected.map((row,side)=>{
    assert.equal(row.side,side);
    const outcome=mixedCore(side,row.threshold,30000,Infinity);
    assert.equal(outcome.ok,true);
    const record={side,threshold:outcome.required,guaranteed:outcome.required+1,
      denominator:outcome.denominator,nodes:outcome.nodes,worst_terminal_bound:outcome.floor,
      initial_excluded_upper:outcome.old[0]};
    assert.deepEqual(record,row);
    return record;
  });
}
console.log('Conditioned core bounds',JSON.stringify(checkConditionedCore()));
