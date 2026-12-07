"use strict";

function partialRegression(m, maxMissing) {
  const choose=(n,r)=>{const masks=[];for(let x=0;x<1<<n;x++){if(pop(x)===r)masks.push(x);}return masks;};
  const pop=x=>{let k=0;for(;x;x&=x-1)++k;return k;};
  const n=m+2;
  const oldTriples=choose(m,3), pairs=choose(m,2), oldQuads=choose(m,4);
  const oldCount=oldTriples.length, pairCount=pairs.length;
  // The low oldCount positions of the first word represent precisely the
  // old family. All rooted triples are stored in the remaining positions.
  const triples=oldTriples.map(x=>x<<2).concat(choose(n,3).filter(t=>(t&3)!==0));
  const index=new Map(triples.map((t,i)=>[t,i]));
  const quadChecks=choose(n,4).map(q=>{
    let lo=0,hi=0;
    for(const t of triples) if((t&q)===t) {
      const i=index.get(t);if(i<32)lo|=1<<i;else hi|=1<<(i-32);
    }
    return [lo,hi];
  });
  const constraints=oldTriples.map(t=>pairs.map((p,i)=>(p&t)===p?i:-1).filter(i=>i>=0));
  const oldSafe=Array.from({length:1<<oldCount},(_,f)=>oldQuads.every(q=>
    oldTriples.some((t,j)=>(t&q)===t && !(f&1<<j))));
  const checked=Array.from({length:maxMissing+1},()=>({partialAssignments:0,checkedFamilies:0,safe:0}));
  const colours=new Int8Array(pairCount);
  function visit(i,k){
    if(k>maxMissing)return;
    if(i<pairCount){
      colours[i]=0;visit(i+1,k+1);
      colours[i]=1;visit(i+1,k);
      colours[i]=2;visit(i+1,k);
      return;
    }
    let lo=0,hi=0;
    function add(t){const j=index.get(t);if(j<32)lo|=1<<j;else hi|=1<<(j-32);}
    for(let v=0;v<m;v++)add(3|1<<(v+2));
    for(let j=0;j<pairCount;j++)if(colours[j])add(colours[j]|pairs[j]<<2);
    if(pop(lo>>>0)+pop(hi>>>0)!==m+pairCount-k)throw Error("root slot count");
    let forbidden=0;
    for(let j=0;j<oldCount;j++){
      const [a,b,c]=constraints[j];
      if(colours[a]&&colours[a]===colours[b]&&colours[a]===colours[c])forbidden|=1<<j;
    }
    const relevant=quadChecks.filter(([,h])=>(hi&h)===h).map(([l])=>l);
    const r=checked[k];r.partialAssignments++;
    for(let core=0;core<1<<oldCount;core++){
      const all=lo|core;
      let safe=true;
      for(const q of relevant)if((all&q)===q){safe=false;break;}
      const expected=oldSafe[core] && (core&forbidden)===0;
      if(safe!==expected)throw Error("full-star partial criterion: "+[m,k,core,colours]);
      r.checkedFamilies++;if(safe)r.safe++;
    }
  }
  visit(0,0);
  return {oldOrder:m,totalOrder:n,partialPalette:[0,1,2],maxMissing,checked};
}

if (typeof module!=="undefined" && require.main===module)
  console.log(JSON.stringify([2,3,4,5].map(m=>partialRegression(m,m<5?m*(m-1)/2:2)),null,2));
