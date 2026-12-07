"use strict";
function demand(ok,message){ if(!ok) throw new Error(message); }
function pairs(xs){
  const p=[];
  for(let i=0;i<xs.length;i++)for(let j=i;j<xs.length;j++)p.push([xs[i],xs[j]]);
  return p;
}
function tripleUnique(xs){
  const sums=new Set();
  for(let i=0;i<xs.length;i++)for(let j=i;j<xs.length;j++)for(let k=j;k<xs.length;k++){
    const v=xs[i]+xs[j]+xs[k];
    if(sums.has(v))return false;
    sums.add(v);
  }
  return true;
}
function enumeratePermutations(n,visit,chosen=[]){
  if(chosen.length===n){visit(chosen.map(BigInt));return;}
  for(let i=0;i<n;i++)if(!chosen.includes(i))enumeratePermutations(n,visit,[...chosen,i]);
}
function exercise(blocks,includePermutations){
  const n=blocks.length,R=16n,H=blocks.map((_,j)=>R**BigInt(j));
  const big=8n*H[n-1]+1n;
  const all=[],source=[],internal=new Map();
  blocks.forEach((b,j)=>{
    for(const v of b){
      demand(v>=0n&&v<=H[j],"width");
      all.push({i:j,x:10n*H[j]+v});
      source.push(big*4n**BigInt(j)+v);
    }
    for(let a=0;a<b.length;a++)for(let l=0;l<a;l++){
      const d=b[a]-b[l];
      demand(d*d>H[j]&&!internal.has(d),"spacing or native uniqueness");
      internal.set(d,j);
    }
  });
  demand(tripleUnique(source),"source B3");
  let trials=0,passing=0,failing=0,lookups=0,hits=0;
  function trial(t){
    const highest=t.reduce((m,v)=>v>m?v:m,0n),M=3n*highest+1n;
    const predicted=new Set(),rawPairs=pairs(all),buckets=new Map();
    for(const [a,b] of rawPairs){
      const tag=t[a.i]+t[b.i],raw=a.x+b.x;
      const others=buckets.get(tag)||[];
      for(const [i,j,x] of others){
        if(i===a.i||i===b.i||j===a.i||j===b.i)continue;
        const k=Math.max(a.i,b.i,i,j),d=raw>x?raw-x:x-raw;
        demand(d>0n,"dominance at largest unmatched lower index");
        lookups++;
        const witness=internal.get(d);
        if(witness!==undefined&&witness>k){
          demand(witness<=2*k+3,"integer lookahead horizon");
          predicted.add(witness);hits++;
        }
      }
      others.push([a.i,b.i,raw]);buckets.set(tag,others);
    }
    const good=tripleUnique(all.map(row=>M*row.x+t[row.i]));
    demand(good===(predicted.size===0),"pair lookup vs exact triple sums");
    trials++;if(good)passing++;else failing++;
  }
  if(includePermutations)enumeratePermutations(n,trial);
  trial(blocks.map((_,j)=>BigInt(j)));
  trial(blocks.map((_,j)=>BigInt(7*j+(j*j%3))));
  trial(blocks.map((_,j)=>2n**BigInt(j)));
  return {blocks:n,sites:all.length,trials,passing,failing,lookups,hits};
}
function packing(){
  let parents=0,inequalities=0,prunings=0,deletions=0;
  for(let mask=1;mask<(1<<12);mask++){
    const a=Array.from({length:12},(_,i)=>i).filter(i=>mask&(1<<i));
    if(!tripleUnique(a))continue;parents++;
    const gaps=new Set();
    for(const u of a)for(const v of a)if(u>v)gaps.add(u-v);
    for(let T=1;T<=12;T++){
      const m=Math.max(...a.map(v=>a.filter(x=>v<=x&&x<=v+T).length));
      for(let b=1;b<=12;b++){
        const d=[...gaps].filter(x=>b<=x&&x<=b+T).length;
        demand((m-1)*d<=2*(2*T+1),"signed packing");inequalities++;
      }
      const keep=new Set(a);
      for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){
        if(a[i]-a[j]<=T&&keep.has(a[i])&&keep.has(a[j]))keep.delete(a[i]);
      }
      demand(a.length-keep.size<=[...gaps].filter(v=>v<=T).length,"deletion count");
      for(const x of keep)for(const y of keep)if(x>y)demand(x-y>T,"residual spacing");
      prunings++;deletions+=a.length-keep.size;
    }
  }
  return {parents,inequalities,prunings,deletions};
}
function run(){
  const rows=[
    [[0n],[0n],[0n],[0n,2250n]],
    [[0n],[0n],[0n],[0n],[0n,38250n]],
    [[0n],[0n],[0n,150n],[0n]],
    [[0n],[0n],[0n],[0n],[0n],[0n,38250n]],
    [[0n],[0n],[0n],[0n],[0n,38902n]]
  ].map(b=>exercise(b,true));
  demand(rows[0].failing>0&&rows[1].failing>0&&rows[2].failing===0&&rows[4].failing===0,"coverage");
  return {rows,packing:packing()};
}
console.log(JSON.stringify(run(),null,2));
