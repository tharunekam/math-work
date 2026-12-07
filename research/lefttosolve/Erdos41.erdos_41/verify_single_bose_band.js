// Deterministic replay for complete cubic Bose charts lifted into [0,2v).
// Run with Node.js. A hit at d always refers to ordinary equality of integers.
"use strict";
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function rng(seed) { return () => { seed=(Math.imul(seed,1664525)+1013904223)>>>0; return seed/4294967296; }; }
function chart(q) {
  const v=q**3-1, mod=x=>(x%q+q)%q;
  for(let c=1;c<q;c++) for(let b=0;b<q;b++) for(let a=0;a<q;a++) {
    if(Array.from({length:q},(_,x)=>mod(((x+a)*x+b)*x+c)).includes(0))continue;
    let x=1,y=0,z=0;
    const logs=new Array(q);
    for(let j=0;j<v;j++){
      if(j&&x===1&&y===0&&z===0)break;
      if(y===1&&z===0)logs[x]=j;
      [x,y,z]=[mod(-c*z),mod(x-b*z),mod(y-a*z)];
      if(j===v-1&&x===1&&y===0&&z===0){
        if(logs.filter(Number.isInteger).length!==q)throw Error("incomplete chart");
        return {v,logs,polynomial:[c,b,a,1]};
      }
    }
  }
  throw Error("primitive chart not found");
}
function rotate(s,v){
  s=[...s].sort((a,b)=>a-b);
  let index=0, gap=0;
  for(let i=0;i<s.length;i++){const d=(s[(i+1)%s.length]-s[i]+v)%v;
    if(d>gap){gap=d;index=(i+1)%s.length;}}
  const cut=s[index];
  return {row:s.map(x=>(x-cut+v)%v).sort((a,b)=>a-b),gap};
}
function test(q,random){
  const {v,logs,polynomial}=chart(q), R=q*q+q+1,L=Math.max(1,Math.floor(q*q/10));
  let best=null;
  for(let t=0;t<80;t++){
    let u; do{u=1+Math.floor(random()*(v-1));}while(gcd(u,v)!==1);
    const {row,gap}=rotate(logs.map(x=>x*u%v),v); if(gap<L)throw Error("bad cut");
    let frozen=new Set();
    for(let i=0;i<q;i++)for(let j=0;j<i;j++)if(row[i]-row[j]<=L){frozen.add(i);frozen.add(j);}
    for(let trial=0;trial<22;trial++){
      const ys=row.map((x,i)=>x+(!frozen.has(i)&&random()<0.5?v:0));
      const sums=[];
      for(let i=0;i<q;i++)for(let j=0;j<=i;j++)sums.push(ys[i]+ys[j]);
      const has=new Set(sums);let d=1;
      for(;d<R;d++)if(!sums.some(s=>has.has(s+d)))break;
      if(!best||d-1>best.band)best={q,v,polynomial,u,L,gap,frozen:frozen.size,band:d-1,sites:ys};
    }
  }
  const sums=new Set();
  for(let i=0;i<q;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const s=best.sites[i]+best.sites[j]+best.sites[k]; if(sums.has(s))throw Error("B3 collision"); sums.add(s);
  }
  const two=new Set();
  for(const x of best.sites)for(const y of best.sites)two.add(x+y);
  if([...two].some(s=>two.has(s+R)))throw Error("scalar exclusion");
  return best;
}
function replay(){
 const rand=rng(410048);return [5,7,11,13,17,19,23,29,31].map(q=>test(q,rand));
}
if(require.main===module){
 const all=replay(),expected=[22,43,59,141,110,179,216,255,306];
 for(let i=0;i<all.length;i++)if(all[i].band!==expected[i]||all[i].band<all[i].L)throw Error("unexpected ordinary band");
 console.log(JSON.stringify(all,null,2));
}
