import assert from 'node:assert/strict';
let checked=0, weak=0, contractions=0, induced=0;
for(let n=2;n<=5;n++){
  let pairs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  let base=n<=4?3:2;
  for(let code=0;code<base**pairs.length;code++){
    let a=code,edges=[];
    for(let [i,j] of pairs){
      let w=a%base;a=Math.floor(a/base);
      for(let p=0;p<w;p++)edges.push([i,j]);
    }
    let reached=new Set([0]);
    for(let z=0;z<n;z++)for(let [i,j] of edges)
      if(reached.has(i)||reached.has(j)){reached.add(i);reached.add(j)}
    if(reached.size!==n)continue;
    for(let k=1;k<=3;k++){
      checked++;
      if(edges.length>k*(n-1))continue;
      weak++;
      let blocks=Array.from({length:n},(_,i)=>[i]),q=edges.slice();
      while(true){
        let t=blocks.length;
        assert(t>=2&&q.length<=k*(t-1));
        let mask=0;
        for(let u=1;u<(1<<t);u++){
          let size=0;
          for(let i=0;i<t;i++)size+=(u>>i)&1;
          let m=q.filter(([i,j])=>((u>>i)&1)&&((u>>j)&1)).length;
          induced++;
          if(m>k*(size-1)){mask=u;break}
        }
        if(!mask)break;
        assert(mask!==(1<<t)-1);
        let map=[],merged=[],next=[];
        for(let i=0;i<t;i++)if(mask&(1<<i)){map[i]=0;merged.push(...blocks[i])}
        next.push(merged);
        for(let i=0;i<t;i++)if(!(mask&(1<<i))){map[i]=next.length;next.push(blocks[i])}
        q=q.map(([i,j])=>[map[i],map[j]]).filter(([i,j])=>i!==j);
        blocks=next;contractions++;
      }
    }
  }
}
let e=[];
for(let i=0;i<3;i++)for(let j=3;j<6;j++)e.push([i,j]);
let cutMin=Infinity;
for(let u=1;u<63;u++)
  cutMin=Math.min(cutMin,e.filter(([i,j])=>((u>>i)&1)!==((u>>j)&1)).length);
assert.equal(cutMin,3);
for(let a=0;a<=3;a++)for(let b=0;b<=3;b++)
  if(a+b>0)assert(a*b<=2*(a+b-1));
assert.deepEqual({checked,weak,contractions,induced},
  {checked:4122,weak:2556,contractions:36,induced:63061});
console.log(JSON.stringify({checked,weak,contractions,induced,K33:{cutMin,edges:e.length,budget:10}},null,2));
