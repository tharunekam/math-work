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
 const secondAnchors=[];
 for(let r=0;r<13;r++){
   const group=[];
   for(let v=0;v<29;v++){
     const taken=new Uint8Array(64),remaining=[new Map(),new Map()],intersections=new Map();
     for(const [cl,a,b,c,d] of slices7){
       if(a===r||b===v){taken[cl]++;continue;}
       const jointKey=c*421+d;
       if(!intersections.has(jointKey))intersections.set(jointKey,new Uint8Array(64));
       intersections.get(jointKey)[cl]++;
       for(const [k,hit] of [[0,c],[1,d]]){
         const rows=remaining[k],vec=rows.get(hit);
         if(vec)vec[cl]++;else{const vec=new Uint8Array(64);vec[cl]=1;rows.set(hit,vec);}
       }
     }
     group.push([sparse(taken),...remaining.map(col=>[...col].map(([v,bin])=>[v,sparse(bin)])),
        new Map([...intersections].map(([v,bin])=>[v,sparse(bin)]))]);
   }
   secondAnchors.push(group);
 }
 function maximum(rows,bin){
   let top=0;
   for(const row of rows){const w=weight(row,bin);if(w>top)top=w;}
   return top;
 }
 function caps(bin){
   const anchors=conditional.map(([taken,groups],r)=>{
     const rest=maximum(groups[1],bin)+maximum(groups[2],bin);
     const initial=weight(taken,bin)+maximum(groups[0],bin)+rest;
     return {r,rest,initial};
   });
   anchors.sort((a,b)=>b.initial-a.initial);
   let best=0;
   for(const {r,rest,initial} of anchors){
     if(initial<=best)break;
     const choose=secondAnchors[r].map(([taken,col1,col2,cross])=>[weight(taken,bin),col1,col2,cross]);
     choose.sort((a,b)=>b[0]-a[0]);
     for(const [t,c1,c2,cross] of choose){
       if(t+rest<=best)break;
       const collections=[c1,c2].map(col=>col.map(([v,b])=>[v,weight(b,bin)]).sort((a,b)=>b[1]-a[1]));
       const [first,second]=collections;
       if(!first.length||!second.length){if(t>best)best=t;continue;}
       for(const [u,x] of first){
         if(t+x+second[0][1]<=best)break;
         for(const [v,y] of second){
           if(t+x+y<=best)break;
           const meet=cross.get(421*u+v),hits=t+x+y-(meet?weight(meet,bin):0);
           if(hits>best)best=hits;
         }
       }
     }
   }
   return [best];
 }
 function auditInnerMaximum(bin){
   const items=slices7.filter(cell=>bin[cell[0]]>0);
   const distinct=(input,field)=>[...new Set(input.map(row=>row[field]))];
   let best=0;
   for(const a of distinct(items,1))for(const b of distinct(items,2)){
     let before=0;const left=[];
     for(const cell of items){
       if(cell[1]===a||cell[2]===b) before+=bin[cell[0]];
       else left.push(cell);
     }
     best=Math.max(best,before);
     for(const c of distinct(left,3)){
       let taken=before,top=0;const last=new Map();
       for(const cell of left){
         if(cell[3]===c) taken+=bin[cell[0]];
         else{
           const v=(last.get(cell[4])??0)+bin[cell[0]];
           last.set(cell[4],v);top=Math.max(top,v);
         }
       }
       best=Math.max(best,taken+top);
     }
   }
   if(caps(bin)[0]!==best)throw Error('inner assignment enumeration disagrees');
 }
 for(let i=0;i<64;i++){
   const b=new Uint8Array(64);b[i]=1;auditInnerMaximum(b);
 }
 const b=new Uint8Array(64);b[0]=2;b[17]=3;b[43]=1;auditInnerMaximum(b);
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


const expected=JSON.parse(readFileSync(new URL('seven-four-prime-core.json',import.meta.url),'utf8'));
export const fourPrimeCore = expected.map((v,i)=>{
  const p=mixedCore(i,v.threshold,30000,Infinity);
  assert.equal(p.ok,true);
  const record={side:i,threshold:p.required,guaranteed:p.required+1,denominator:p.denominator,
    nodes:p.nodes,worst_terminal_bound:p.floor,initial_excluded_exact:p.old[0],independent_inner_tests:65};
  assert.deepEqual(record,v);return record;
});
console.log('Exact joint four-prime exclusion',JSON.stringify(fourPrimeCore));
