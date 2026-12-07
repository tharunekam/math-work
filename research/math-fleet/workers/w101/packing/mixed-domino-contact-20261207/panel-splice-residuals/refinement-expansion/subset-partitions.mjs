function wallPairPossible(s,ks){const sets=new Set();function fit(i,left,mask){if(!left){sets.add(mask);return}if(i===ks.length)return;fit(i+1,left,mask);for(let w=ks[i];w<=ks[i]+1&&w<=left;w++)fit(i+1,left-w,mask|(1<<i));}fit(0,s,0);let spanning=0;ks.forEach((k,i)=>{if(k+1>=s)spanning|=1<<i});for(const a of sets)for(const b of sets)if(!(a&b&~spanning))return true;return false}

export function countPartitions(input, omitted=new Set()){
 const {width:side,labels}=input, n=labels.length;
 if (n>25)throw Error('Too many masks for the in-memory area cache');
 const all=2**n-1,area=new Int32Array(all+1),slots=new Map(),groups=Array.from({length:n},()=>[]),roots=new Int16Array(side*side+1);
 for(let s=2;s<=side;s+=2)roots[s*s]=s;
 for(let m=1;m<all;m++){
  const i=31-Math.clz32(m),t=m^(1<<i),s=roots[area[m]=area[t]+labels[i]*(labels[i]+1)];
  if(!s||labels[i]>=s)continue;
  const g={m,s,fit:!!t&&labels[i]+labels[31-Math.clz32(t)]<=s};
  slots.set(m,g);groups[31-Math.clz32(m&-m)].push(g);
 }
 const cache=new Map([[0,[1,1,1,1]]]);
 function opposite(g){
   if(g.wall!==undefined)return g.wall;
   const ks=labels.filter((_,i)=>g.m&(1<<i));
   return g.wall=wallPairPossible(g.s,ks);
 }
 function accepted(g){
  if(g.keep!==undefined)return g.keep;
  let m=0n;for(let i=0;i<n;i++)if(g.m&(1<<i))m|=1n<<BigInt(labels[i]-1);
  return g.keep=!omitted.has(m.toString(16));
 }
 function totals(open){
  if(cache.has(open))return cache.get(open);
  const bit=open&-open,rest=open^bit,list=groups[31-Math.clz32(bit)],sums=[0,0,0,0];
  function extend(g){
   const a=totals(open^g.m);sums[0]+=a[0];if(!a[1]||!g.fit)return;
   sums[1]+=a[1];if(!a[2]||!opposite(g))return;
   sums[2]+=a[2];if(a[3]&&accepted(g))sums[3]+=a[3];
  }
  let options=1; for(let z=rest;z&&options<list.length;z^=z&-z)options*=2;
  if(options<list.length){
   for(let sub=rest;;sub=(sub-1)&rest){const g=slots.get(bit|sub);if(g)extend(g);if(!sub)break;}
  } else for(const g of list)if((g.m&open)===g.m)extend(g);
  cache.set(open,sums);return sums;
 } 
 return totals(all);
}