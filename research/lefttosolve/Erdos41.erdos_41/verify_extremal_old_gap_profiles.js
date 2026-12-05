'use strict';
function profiles(delta){
  const radius=delta?7:9,answer=[];
  for(let mask=0;mask<2**(radius+1);++mask){
    const S=new Set(Array.from({length:radius+1},(_,i)=>i).filter(i=>mask&(1<<i)));
    const low=[...S].map(s=>-s);
    // grade-one gaps N+a which can be summands, with a<=radius+delta.
    const vals=[...low,...Array.from({length:radius+delta},(_,i)=>i+1)].sort((a,b)=>a-b);
    const seen=new Set(),triples=[];let ok=true;
    for(let i=0;i<vals.length;++i)for(let j=i;j<vals.length;++j){
      const a=vals[i],b=vals[j],w=a+b;
      if(w>delta || S.has(-w/2))continue;
      const labels=['a'+a,'a'+b,'w'+w];
      if(i===j||labels.some(x=>seen.has(x)))ok=false;
      labels.forEach(x=>seen.add(x));triples.push([a,b,w]);
    }
    if(ok)answer.push({S:[...S],triples});
  }
  return answer;
}
const result=[profiles(0),profiles(1)];
const expected=[[[],[0],[1],[0,1]],[[],[0]]];
if(JSON.stringify(result.map(row=>row.map(v=>v.S)))!==JSON.stringify(expected))throw Error('wrong profiles');
console.log(JSON.stringify(result));
