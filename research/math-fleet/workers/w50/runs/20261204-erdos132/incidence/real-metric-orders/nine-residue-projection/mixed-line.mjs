import assert from 'node:assert/strict';
const short=[0,0,1,3,5], weights=[0,1,1,6,10,2];
const cost=[[0,0,0,0,0],[0,1,2,3,4],[0,2,3,3,5],[0,3,3,3,6],[0,4,5,6,7]];
const result=[];
for(let k=1;k<=5;k++){
  const w=weights[k], rows=[];
  for(let a=0;a<=4;a++)for(let b=a;b<=4;b++)for(let c=b;c<=4;c++){
    if(Math.max(cost[a][b],cost[a][c],cost[b][c])>k||
       (a===3&&b===3&&c===3)||(k===3&&a>0&&b===3&&c===3)) continue;
    const s=a+b+c,e=a*b+b*c+c*a,d=short[a]+short[b]+short[c];
    const slack=(k+w)*s-2*e-w*d;
    assert.ok(slack>=0);
    rows.push({sizes:[a,b,c],s,e,d,slack});
  }
  assert.equal(rows.length,[0,7,9,18,22,25][k]);
  result.push({k,w,accepted:rows.length,rejected:35-rows.length,rows});
}
console.log(JSON.stringify(result,null,2));
