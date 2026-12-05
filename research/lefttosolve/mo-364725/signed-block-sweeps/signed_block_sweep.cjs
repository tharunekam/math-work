"use strict";
// Exhaust all signed simple graphs on at most five vertices and, independently,
// all pairs of opposite parallel edges on at most four vertices.
function testSize(n, parallel) {
  const pairs = [];
  for (let a=0; a<n; ++a) for (let b=a+1; b<n; ++b) pairs.push([a,b]);
  const radix=parallel?4:3, limit=radix**pairs.length, full=(1<<n)-1;
  const totals={n,parallel,encodings:limit,connected:0,balanced:0,multipleUnbalanced:0,connectedSignings:0,antipodalCertificates:0};
  for (let encoding=0; encoding<limit; ++encoding) {
    const edges=[], incident=Array.from({length:n},()=>[]);
    let digits=encoding;
    for (const [a,b] of pairs) {
      const state=digits%radix; digits=Math.floor(digits/radix);
      for (let neg=0; neg<2; ++neg) if (state & (1<<neg)) {
        const e=edges.length; edges.push([a,b,neg]);incident[a].push(e);incident[b].push(e);
      }
    }
    const disc=Array(n).fill(0),low=Array(n).fill(0),stack=[],blocks=[];
    let timer=0;
    function visit(v,parent) {
      disc[v]=low[v]=++timer;
      for(const e of incident[v]) {
        if(e===parent)continue;
        const [a,b]=edges[e],w=v===a?b:a;
        if(!disc[w]) {
          stack.push(e);visit(w,e);low[v]=Math.min(low[v],low[w]);
          if(low[w]>=disc[v]) {
            const block=[];let x;
            do {x=stack.pop();block.push(x);} while(x!==e);
            blocks.push(block);
          }
        } else if(disc[w]<disc[v]) {
          stack.push(e);low[v]=Math.min(low[v],disc[w]);
        }
      }
    }
    visit(0,-1);if(timer<n)continue;
    ++totals.connected;
    const parts=Array.from({length:n},(_,i)=>i);
    function find(i){while(parts[i]!==i)i=parts[i];return i;}
    let unbalanced=0;
    for(const block of blocks) {
      const consistent=Array.from({length:1<<n},(_,i)=>i).some(signs=>
        block.every(e=>{const [a,b,t]=edges[e];return (((signs>>a)^(signs>>b))&1)===t;}));
      if(consistent) {
        for(const e of block){const [a,b]=edges[e];parts[find(a)]=find(b);}
      } else ++unbalanced;
    }
    if(!unbalanced)++totals.balanced;
    if(unbalanced>=2)++totals.multipleUnbalanced;
    const comp=new Map();
    for(let v=0;v<n;++v){const root=find(v);comp.set(root,(comp.get(root)??0)|(1<<v));}
    const gates=Array.from(comp.values());
    const good=Array(1<<n).fill(false);
    for(let signs=0;signs<=full;++signs) {
      let seen=1;
      for(let old=0;old!==seen;) {
        old=seen;
        for(const [a,b,t] of edges) {
          if((((signs>>a)^(signs>>b))&1)!==t)continue;
          const ends=(1<<a)|(1<<b);if(seen&ends)seen|=ends;
        }
      }
      if(seen===full){good[signs]=true;++totals.connectedSignings;}
    }
    const baseline=good.findIndex(Boolean);
    if(baseline<0)throw Error("no connected signing");
    for(let x=0;x<=full;++x)if(good[x])for(const gate of gates){
      const change=(x^baseline)&gate;
      if(change!==0&&change!==gate)throw Error("balanced component signs were not forced");
    }
    function sweep(start,moved,used) {
      if(moved===full)return true;
      if(used.has(moved))return false;
      used.add(moved);
      for(const gate of gates)if(!(moved&gate)&&good[start^moved^gate]&&sweep(start,moved|gate,used))return true;
      return false;
    }
    if(!good.some((ok,start)=>ok&&sweep(start,0,new Set())))throw Error("no component sweep");
    ++totals.antipodalCertificates;
  }
  return totals;
}
function census(){
  const results=[];
  for(let n=1;n<=5;++n)results.push(testSize(n,false));
  for(let n=2;n<=4;++n)results.push(testSize(n,true));
  return results;
}

console.log(JSON.stringify(census(),null,2));
