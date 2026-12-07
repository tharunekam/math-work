"use strict";
function frontier(points) {
  const sorted=points.slice().sort((a,b)=>a[0]-b[0]||b[1]-a[1]), monotone=[];
  for(const v of sorted){
    if(monotone.length&&monotone.at(-1)[0]===v[0])continue;
    while(monotone.length&&monotone.at(-1)[1]<=v[1])monotone.pop();
    monotone.push(v);
  }
  const result=[];
  for(const c of monotone){
    while(result.length>=2){
      const a=result.at(-2),b=result.at(-1);
      if((b[0]-a[0])*(c[1]-b[1])<(b[1]-a[1])*(c[0]-b[0]))break;
      result.pop();
    }
    result.push(c);
  }
  return result;
}
function histogram(row,phase) {
  const [x,y]=row.support,D=x*y,P=BigInt(row.prime),p=Number(P);
  if(2*p>=2**32||BigInt(p)!==P)throw Error("encoding range");
  const fib=[0,1];
  for(let n=2;n<6*D+6;n++)fib.push((fib[n-1]+fib[n-2])%p);
  const side=[2,4].map(h=>Array.from({length:D},(_,a)=>fib[6*a+h]));
  const squared=Array.from({length:D},(_,b)=>Number(BigInt(fib[6*b+phase])**2n%P));
  return [1,2,3].map(mask=>{
    const fixed=(mask&1?1:x)*(mask&2?1:y),paths=[];
    for(let c=0;c<fixed;c++){
      const bins=new Map();
      for(let b=c;b<D;b+=fixed)for(const h of [0,1])for(const f of side[h]){
        let r=f+squared[b];if(r>=p)r-=p;
        const counts=bins.get(r)||[0,0];counts[h]++;bins.set(r,counts);
      }
      const byA=new Map();
      for(const [a,b] of bins.values())if((byA.get(a)??-1)<b)byA.set(a,b);
      paths.push(...frontier([...byA]));
    }
    return [mask,frontier(paths)];
  });
}
function sortedCounts(row,phase) {
  const P=BigInt(row.prime),p=Number(P),D=row.support.reduce((a,b)=>a*b,1);
  function fib(n){if(!n)return [0n,1n];const [a,b]=fib(Math.floor(n/2)),c=a*(2n*b-a+P)%P,d=(a*a+b*b)%P;return n%2?[d,(c+d)%P]:[c,d];}
  const side=[2,4].map(h=>Array.from({length:D},(_,t)=>Number(fib(6*t+h)[0])));
  const squared=Array.from({length:D},(_,t)=>Number(fib(6*t+phase)[0]**2n%P));
  return [1,2,3].map(mask=>{
    const fixed=row.support.reduce((v,s,i)=>mask&(1<<i)?v:v*s,1),byA=new Map();
    for(let c=0;c<fixed;c++){
      const arr=new Uint32Array(2*D*(D/fixed));let end=0;
      for(let b=c;b<D;b+=fixed)for(let a=0;a<D;a++)for(let h=0;h<2;h++)arr[end++]=2*((side[h][a]+squared[b])%p)+h;
      arr.sort();let i=0;
      while(i<end){const residue=arr[i]>>>1;let a=0,b=0;while(i<end&&(arr[i]>>>1)===residue){if(arr[i++]&1)b++;else a++;}if((byA.get(a)??-1)<b)byA.set(a,b);}
    }
    const hull=[];let largest=-1;
    for(const c of [...byA].sort((u,v)=>v[0]-u[0])){
      if(c[1]<=largest)continue;
      largest=c[1];
      while(hull.length>=2){
        const a=hull.at(-2),b=hull.at(-1);
        if((b[0]-a[0])*(c[1]-a[1])>(b[1]-a[1])*(c[0]-a[0]))break;
        hull.pop();
      }
      hull.push(c);
    }
    return [mask,hull.reverse()];
  });
}
function verifyPair(row) {
  const exact=[];
  for(let j=0;j<6;j++){
    const a=histogram(row,j);
    if(JSON.stringify(a)!==JSON.stringify(sortedCounts(row,j)))throw Error("independent hulls "+row.prime);
    if(row.full)for(const [mask,h] of a){
      const scalar=mask===3?row.full[j]:row.partial[row.support[mask===1?0:1]][j];
      const newCaps=[Math.max(...h.map(v=>v[0])),Math.max(...h.map(v=>v[1])),Math.max(...h.map(v=>v[0]+v[1]))];
      if(String(scalar)!==String(newCaps))throw Error("original coordinate bounds "+row.prime);
    }
    exact.push(a);
  }
  return {prime:row.prime,support:row.support,exact};
}
module.exports={frontier,histogram,sortedCounts,verifyPair};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
  const model=read("complete-model-inputs.json");
  for(const filename of process.argv.slice(2))for(const row of read(filename)){
    const primeRow=model.data.known[row.support.join(",")].find(v=>v.prime===row.prime);
    if(JSON.stringify(verifyPair(primeRow))!==JSON.stringify(row))throw Error("saved hull "+row.prime);
    console.log(row.prime,18);
  }
}
