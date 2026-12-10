function primary(){
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const f=(a,b=1)=>{a=BigInt(a);b=BigInt(b);let d=gcd(a,b);return [a/d,b/d]};
 const add=(a,b)=>f(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]),div=(a,b)=>f(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1];
 const sub=(a,b)=>add(a,[-b[0],b[1]]), fmt=a=>a.join("/");
 const n=4, full=(1<<n)-1, indices=m=>Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1);
 let seed=19740513;const rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k};
 const tuples=(mask,ds)=>{let a=[Array(n).fill(-1)];for(const v of indices(mask)){let b=[];for(const x of a)for(let j=0;j<ds[v];j++){let y=x.slice();y[v]=j;b.push(y)}a=b}return a};
 const size=(mask,ds)=>indices(mask).reduce((a,v)=>a*ds[v],1);
 let accepted=0, tested=0, inequalities=0,proper=0,strictGain=0;
 function check(ds,lam,events,force=false){
  tested++;let load=Array(n).fill(f(0)),fullLoad=Array(n).fill(f(0));let properHere=0;
  for(const e of events) for(const v of indices(e.mask)){
   let best=null,fullCost=null,chosen=0;
   for(let d=e.mask;d;d=(d-1)&e.mask)if(d>>v&1){
    let counts=new Map(),max=0;
    for(const x of e.bad){let k=indices(e.mask^d).map(w=>x[w]).join(",");let c=(counts.get(k)||0)+1;counts.set(k,c);if(c>max)max=c}
    let cost=f(max,size(d,ds));for(const w of indices(d))if(w!==v)cost=div(cost,lam[w]);
    if(d===e.mask)fullCost=cost;
    if(best===null||cmp(cost,best)<0n){best=cost;chosen=d}
   }
   load[v]=add(load[v],best);fullLoad[v]=add(fullLoad[v],fullCost);if(chosen!==e.mask)properHere++;
  }
  const pass=load.every((a,v)=>cmp(a,sub(f(1),lam[v]))<=0n);
  if(force&&!pass)throw Error("explicit example rejected");
  if(!pass)return;
  accepted++;proper+=properHere;
  if(fullLoad.some((a,v)=>cmp(a,sub(f(1),lam[v]))>0n))strictGain++;
  let prob=[];
  for(let u=0;u<=full;u++){
   const active=events.filter(e=>(e.mask&u)===e.mask);
   let good=0;for(const x of tuples(u,ds))if(!active.some(e=>e.bad.some(y=>indices(e.mask).every(v=>x[v]===y[v]))))good++;
   prob[u]=f(good,size(u,ds));
   for(const v of indices(u)){if(cmp(prob[u],mul(lam[v],prob[u^(1<<v)]))<0n)throw Error("deletion inequality");inequalities++}
  }
  if(cmp(prob[full],lam.reduce(mul,f(1)))<0n)throw Error("global lower bound");
  return {load:load.map(fmt),fullLoad:fullLoad.map(fmt),prob:fmt(prob[full])}
 }
 for(let i=0;i<384;i++){
  const ds=Array.from({length:n},()=>3+rnd(3)), lam=Array.from({length:n},()=>[f(1,3),f(1,2),f(2,3)][rnd(3)]);
  let ev=[];let k=1+rnd(7);
  for(let j=0;j<k;j++){let m=1+rnd(full),ts=tuples(m,ds),bad=[];let b=1+rnd(Math.min(3,ts.length));for(let a=0;a<b;a++)bad.push(ts.splice(rnd(ts.length),1)[0]);ev.push({mask:m,bad})}
  check(ds,lam,ev);
 }
 const ds=[3,3,3,3],lam=Array(n).fill(f(1,2));const explicit=check(ds,lam,[{mask:7,bad:tuples(7,ds).filter(x=>x[0]===0&&x[1]!==x[2])}],true);
 if(accepted<20||strictGain<1||explicit.load[0]!=="1/3"||explicit.load[1]!=="4/9"||explicit.load[2]!=="4/9")throw Error("coverage");
 return {status:"PASS",tested,accepted,subset_inequalities:inequalities,proper_subset_minima:proper,strict_gain_cases:strictGain,explicit};
}
console.log(JSON.stringify(primary()));
