// Forward arbitrary-driver image computed twice, by individual rows
// and by groups with a common tail and opposite boundary bits.
const tick=(b,x)=>(x>>1n)^(x|((x<<1n)+BigInt(b)));
const singleton=x=>[x];
const members=k=>k.split(",").map(BigInt);
const children=x=>{let a=tick(0,x),b=tick(1,x);return (a&1n)?[b,a]:[a,b]};
const expand=s=>{
 if(s.length===1){let x=s[0];return (x&1n)?[singleton(tick(0,x))]:[children(x)]}
 const [lo,hi]=s;
 if((lo&1n)!==0n||hi!==lo+1n)throw Error("invalid pair");
 const c=children(lo),v=tick(0,hi);
 if(lo&2n){if(v!==c[0])throw Error("missing merger");return [c]}
 if(!(v&1n))throw Error("additional row was white");
 return [c,singleton(v)];
};
let testedPairs=0;
for(let i=0n;i<65536n;i++){
 const xs=[i*2n,i*2n+1n];
 const a=new Set(xs.flatMap(x=>[tick(0,x),tick(1,x)]));
 const b=new Set(expand(xs).flat());
 if(a.size!==b.size||[...a].some(x=>!b.has(x)))throw Error("one-step equivalence");testedPairs++;
}
let steps=0;
const examples=[];
for(const seed of [0n,1n,2n,3n,15n,341n]){
 let W=1,B=1,P=2;
 let grouped=new Map([[String(seed),1]]),direct=new Set([seed]);
 const layers=[];
 for(let n=0;n<=60;n++){
  const dedup=new Set;let count=0;
  for(const [key,a] of grouped){const xs=members(key);for(const x of xs)dedup.add(x);count+=xs.length*a}
  if(direct.size!==dedup.size||[...direct].some(x=>!dedup.has(x))||count>((seed&1n)?B:W))throw Error("mismatch");
  layers.push({n,distinct:direct.size,cover:count,upper:(seed&1n)?B:W});
  if(n===60)break;
  const next=new Map;
  for(const [key,a] of grouped)for(const g of expand(members(key))){const k=g.join(",");next.set(k,(next.get(k)||0)+a);steps++}
  const d=new Set;
  for(const x of direct){d.add(tick(0,x));d.add(tick(1,x))}
  grouped=next;direct=d;[W,B,P]=[P,W,P+B];
 }
 examples.push({seed:String(seed),layers});
}
console.log(JSON.stringify({testedPairs,steps,recurrence:"C(n+3) = C(n+2) + C(n), C(0..2) = 1,2,3",examples},null,2));
