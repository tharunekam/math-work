"use strict";

function check(test,label){if(!test)throw Error(label);}
function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}

function enumerate(n){
  const count=1<<(n-1),tables=1<<count,functions=[];
  for(let f=0;f<tables;f++){
    let periods=0;
    for(let z=0;z<count;z++){
      let ok=true;
      for(let x=0;x<count;x++)if(((f>>x)^(f>>(x^z)))&1){ok=false;break;}
      if(ok)periods++;
    }
    if(count<=4*periods)functions.push({f,rank:Math.log2(count/periods),p:pop(f)});
  }
  const states=[0,1,2].map(()=>({graphs:0,profiles:new Set(),max:0,attain:0}));
  const pair=Array.from({length:count},(_,v)=>Array.from({length:tables},(_,f)=>{
    let g=0;for(let x=0;x<count;x++)g+=(((f>>x)&(f>>(x^v))&1)<<x);return g;
  }));
  const chosen=[];
  function extend(i,rank,edges,key){
    if(i===n){
      for(let r=rank;r<=2;r++){
        const s=states[r];s.graphs++;s.profiles.add(key);
        if(edges>s.max){s.max=edges;s.attain=0;}
        if(edges===s.max)s.attain++;
      }
      return;
    }
    for(const entry of functions){
      let safe=true;
      for(let j=0;j<i;j++){
        const v=((1<<i)^(1<<j))>>1;
        if(pair[v][entry.f]&pair[v][chosen[j]]){safe=false;break;}
      }
      if(safe){chosen[i]=entry.f;extend(i+1,Math.max(rank,entry.rank),edges+entry.p,key*(count+1)+entry.p);}
    }
  }
  extend(0,0,0,0);
  let tested=0;
  for(let key=0;key<(count+1)**n;key++){
    const a=Array.from({length:n},(_,i)=>Math.floor(key/(count+1)**i)%(count+1));
    for(let r=0;r<=2;r++){
      const unit=Math.max(1,count/(1<<r));
      const values=a.every(v=>Number.isInteger(v/unit));
      const full=a.filter(v=>v===count).length,high=a.filter(v=>2*v>count).length;
      const fit=values&&(full>0?(full===1&&high===1):high<=4);
      check(states[r].profiles.has(key)===fit,"complete rank-dependent profile set");tested++;
    }
  }
  return {n,profilesTested:tested,ranks:states.map(({graphs,profiles,max,attain})=>
    ({graphs,profiles:profiles.size,maximumEdges:max,attainingGraphs:attain}))};
}

// The proposed graph on any target vector (quarter units).
function construct(a){
  const n=a.length,size=1<<n;
  const preferential=[...Array(n).keys()].sort((i,j)=>(a[j]===3)-(a[i]===3)||i-j);
  const ps=Array.from({length:n},(_,i)=>preferential.indexOf(i));
  const core=n===3?3:4;
  const evenRoot=z=>pop(z)%2===0;
  function edge(x,i){
    if(a[i]===4)return true;
    if(a[i]===0)return false;
    if(a[i]<=2){
      const other=x&~(1<<i),axis=i===0?1:0;
      return pop(other)%2===1&&(a[i]===2||((other>>axis)&1)===0);
    }
    const j=ps[i];check(j<core,"all dense axes in the seed");
    let u=0;for(let k=0;k<core;k++)u|=((x>>preferential[k])&1)<<k;
    const slot=(u&((1<<j)-1))+((u>>>(j+1))<<j);
    if(core===3)return !((0x841>>>(j*4+slot))&1);
    return ((0xe7dbe77e>>>(j*8+slot))&1)===1;
  }
  const rows=Array(n).fill(0);let squares=0;
  for(let x=0;x<size;x++){
    if(evenRoot(x))for(let i=0;i<n;i++)rows[i]+=+edge(x,i);
    for(let i=0;i<n;i++)if(!(x&(1<<i)))for(let j=i+1;j<n;j++)if(!(x&(1<<j))){
      check(!(edge(x,i)&&edge(x,j)&&edge(x^(1<<i),j)&&edge(x^(1<<j),i)),"constructed graph square-free");squares++;
    }
  }
  check(rows.every((v,i)=>8*v===a[i]*size),"constructed exact row densities");
  return squares;
}
const census=[1,2,3,4].map(enumerate);
let constructions=0,checkedSquares=0;
for(let n=3;n<=5;n++)for(let key=0;key<5**n;key++){
  const a=Array.from({length:n},(_,i)=>Math.floor(key/5**i)%5);
  if(a.some(v=>v===4)?a.filter(v=>v>2).length!==1:a.filter(v=>v===3).length>4)continue;
  checkedSquares+=construct(a);constructions++;
}
for(let n=6;n<=12;n++){
  const a=Array.from({length:n},(_,i)=>i<4?3:(i%3));
  checkedSquares+=construct(a);constructions++;
}
console.log(JSON.stringify({census,constructions,checkedSquares},null,2));
