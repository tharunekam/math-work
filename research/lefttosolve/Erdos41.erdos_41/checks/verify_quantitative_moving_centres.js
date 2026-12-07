"use strict";
function check(ok,msg){if(!ok)throw new Error(msg);}
function triples(xs){
  const out=[];
  for(let i=0;i<xs.length;i++)for(let j=i;j<xs.length;j++)for(let k=j;k<xs.length;k++)
    out.push([xs[i],xs[j],xs[k]]);
  return out;
}
function unique(xs){
  const t=triples(xs),keys=new Set(t.map(a=>a[0]+a[1]+a[2]));
  return keys.size===t.length;
}
function finiteTags(r,p){return BigInt(2*p*r+(r*r)%p);}
function radial(){
  const base=[1n,32n,1024n,32768n,1048576n];
  const centres=[1000000000n,1000000000000n];
  const ds=[base[3]+base[0]-base[1]-base[2],base[1]-base[0],30001n];
  const tags=[0,1,2,3].map(r=>finiteTags(r,5)),M=3n*tags[3]+1n;
  const out=[];
  for(const d of ds){
    const row=[...base,base[4]+d];
    const stats={assignments:0,parents:0,rawNonB3:0,mixedSigns:0,reusedSignedLabels:0,encodedTriples:0};
    for(let bits=0;bits<1024;bits++){
      const names=base.map((_,j)=>(bits>>(2*j))&3);names.push(names[4]);
      const parents=row.map((x,i)=>centres[names[i]>>1]+(names[i]%2?-x:x));
      stats.assignments++;
      if(!unique(parents))continue;
      stats.parents++;
      if(!unique(row))stats.rawNonB3++;
      if(new Set(names.map(v=>v%2)).size===2)stats.mixedSigns++;
      if(new Set(names.slice(0,5)).size<5)stats.reusedSignedLabels++;
      const encoded=row.map((x,i)=>M*x+tags[names[i]]);
      check(unique(encoded),"radial signed-centre fold");
      stats.encodedTriples+=triples(row).length;
    }
    out.push(stats);
  }
  check(out[0].rawNonB3>0&&out[1].rawNonB3>0,"nontrivial raw cases");
  return out;
}
function covers(){
  let families=0,changed=0,nonNested=0,totalBounds=0;
  const nc=4,full=1<<nc;
  let seed=87541;
  function rand(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;}
  function bits(x){let n=0;while(x){n+=x&1;x>>=1;}return n;}
  for(let round=0;round<1200;round++){
    const scopes=Array.from({length:17},()=>1+rand()%(full-1)),opt=[];
    for(let j=0;j<scopes.length;j++){
      let best=full-1;
      for(let mask=1;mask<full;mask++)
        if(bits(mask)<bits(best)&&scopes.slice(0,j+1).every(s=>(s&mask)!==0))best=mask;
      opt.push(best);
    }
    const power=opt.map(mask=>Math.ceil(Math.log2(bits(mask))));
    let used=0;
    for(let j=0;j<scopes.length;j++){
      let end=j;
      while(end+1<power.length&&power[end+1]===power[j])end++;
      const now=opt[end];
      used|=now;
      check((scopes[j]&now)!==0&&bits(used)<=4*bits(opt[j]),"merged cover");
      totalBounds++;
      if(j&&opt[j]!==opt[j-1])changed++;
      if(j&&(opt[j]&opt[j-1])!==opt[j-1])nonNested++;
    }
    families++;
  }
  check(nonNested>0,"nonnested coverage");
  return {families,changed,nonNested,totalBounds};
}
const bitCount=x=>x===0n?0:x.toString(2).length;
const chunk=(x,start,width)=>(x>>BigInt(start))&((1n<<BigInt(width))-1n);
function layout(lengths,bounds){
  const fields=[];
  let raw=0,tag=0,coded=0,h=0;
  function add(isTag,start,width){
    fields.push({isTag,start,width,pos:coded});coded+=width+2;
  }
  for(let j=0;j<bounds.length;j++){
    while(h*h<bitCount(bounds[j])){
      add(false,raw,lengths[j]-raw);raw=lengths[j];
      const next=(h+1)*(h+1);
      add(true,tag,next-tag);tag=next;h++;
    }
  }
  add(false,raw,lengths[lengths.length-1]-raw);
  return fields;
}
function adaptive(){
  const configs=[
    [[1,6,17,45,91],[0n,0n,0n,0n,0n]],
    [[1,6,17,45,91],[1n,1n,1n,1n,1n]],
    [[1,6,17,45,91],[0n,0n,3n,3n,3n]],
    [[1,6,17,45,91],[0n,0n,0n,1n<<32n,1n<<32n]],
    [[1,6,17,45,91],[1n,2n,31n,1n<<16n,1n<<25n]],
    [[1,6,17,45,91],[2n,2n,2n,2n,1n<<56n]]
  ];
  let trials=0,budgetChecks=0;
  for(const [lengths,bounds] of configs){
    const fields=layout(lengths,bounds),points=[];
    for(let j=0;j<lengths.length;j++){
      const top=(1n<<BigInt(lengths[j]))-1n;
      for(const x of [0n,top/2n,top])for(const t of [0n,bounds[j]/2n,bounds[j]]){
        const code=fields.reduce((v,f)=>v+(chunk(f.isTag?t:x,f.start,f.width)<<BigInt(f.pos)),0n);
        const stages=Math.ceil(Math.sqrt(bitCount(bounds[j])));
        check(bitCount(code)<=lengths[j]+stages*stages+4*stages,"prefix bit price");
        budgetChecks++;points.push({x,t,code});
      }
    }
    for(const tr of triples(points)){
      const sum=tr.reduce((v,p)=>v+p.code,0n);
      let t=0n,x=0n;
      for(const f of fields){
        const v=chunk(sum,f.pos,f.width+2)<<BigInt(f.start);
        if(f.isTag)t+=v;else x+=v;
      }
      check(x===tr.reduce((v,p)=>v+p.x,0n)&&t===tr.reduce((v,p)=>v+p.t,0n),"exact two-channel triple decode");
      trials++;
    }
  }
  return {configs:configs.length,trials,budgetChecks};
}
function run(){return {radial:radial(),covers:covers(),adaptive:adaptive()};}
console.log(JSON.stringify(run(),null,2));
