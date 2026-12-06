function catalog(r){let out=[];function go(v,p,n){if(v.length===r){if(v.at(-1)<=0)return;let signed=false,tail=0;for(let i=r-1;i>=0;i--){tail+=v[i];if(tail<0)signed=true;}if(p===3&&!signed)return;out.push({v,neg:3-n,pos:3-p});return;}for(let c=-3;c<=3;c++){if(!c)continue;let P=p+Math.max(0,c),N=n+Math.max(0,-c);if(P<=3&&N<=3)go([...v,c],P,N);}}go([],0,0);return out;}
const gcd=(a,b)=>b?gcd(b,a%b):a;
const patterns={};
for(let r=2;r<=6;r++)patterns[r]=catalog(r).map(z=>z.v).filter(v=>
  v.reduce((u,w)=>u+w,0)===0 && v.reduce((u,w)=>gcd(u,Math.abs(w)),0)===1 &&
  v.some((_,i)=>v.slice(i).reduce((a,b)=>a+b,0)<0));
function combinations(n,k,fn,acc=[],i=0){
  if(acc.length===k){fn(acc);return;}
  for(let x=i;x<n;x++){acc.push(x);combinations(n,k,fn,acc,x+1);acc.pop();}
}
function hits(row){
  const out=[];
  for(let r=3;r<=Math.min(6,row.length);r++)combinations(row.length,r,idx=>{
    for(const v of patterns[r])if(v.reduce((s,m,i)=>s+m*row[idx[i]],0)===0)
      out.push({indices:[...idx],vector:v});
  });
  return out;
}
let rng=0x7026f1;
function random(mod){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%mod;}
const examples=[];
for(let r=3;r<=6;r++)for(const v of patterns[r]){
  let result;
  const suffix=v.map((_,i)=>v.slice(i).reduce((a,b)=>a+b,0));
  const neg=suffix.findIndex(x=>x<0),last=suffix.at(-1);
  for(let run=0;run<1000&&!result;run++){
    let gaps=Array.from({length:r-2},()=>1+random(1000));gaps[neg-1]+=20000;
    const sum=gaps.reduce((s,g,i)=>s+suffix[i+1]*g,0);if(sum>=0)continue;
    const row=[0];for(const g of gaps)row.push(row.at(-1)+last*g);row.push(row.at(-1)-sum);
    const observed=hits(row);
    if(observed.length===1&&JSON.stringify(observed[0].vector)===JSON.stringify(v))result=row;
  }
  if(!result)throw Error(JSON.stringify(v));examples.push({vector:v,row:result});
}
const N=19,raw=new Uint8Array(1<<N),catalogued=new Uint8Array(1<<N),sumMask=new Map();
for(let a=0;a<N;a++)for(let b=a;b<N;b++)for(let c=b;c<N;c++){
 const s=a+b+c,mask=(1<<a)|(1<<b)|(1<<c),previous=sumMask.get(s)??[];
 for(const m of previous)raw[m|mask]=1;previous.push(mask);sumMask.set(s,previous);
}
for(let r=3;r<=6;r++)combinations(N,r,idx=>{
 const mask=idx.reduce((s,x)=>s|(1<<x),0);
 if(patterns[r].some(v=>v.reduce((s,m,i)=>s+m*idx[i],0)===0))catalogued[mask]=1;
});
for(let i=0;i<N;i++)for(let mask=0;mask<(1<<N);mask++)if(mask&(1<<i)){
 raw[mask]|=raw[mask^(1<<i)];catalogued[mask]|=catalogued[mask^(1<<i)];
}
let good=0;for(let i=0;i<raw.length;i++){if(raw[i]!==catalogued[i])throw Error('B3 subset '+i);if(!raw[i])good++;}
console.log(JSON.stringify({patterns,examples,domainSize:N,allSubsets:raw.length,B3Subsets:good},null,2));
