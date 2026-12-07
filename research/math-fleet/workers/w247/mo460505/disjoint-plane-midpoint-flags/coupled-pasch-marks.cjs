'use strict';
const assert = require('node:assert/strict');
const {models,range,edges,stars} = require('./pasch-cone-fillings.cjs');
const forbidden=-12000;
function sourceFactors(model) {
  const configs=model.pasches.map(lines=>lines.map(l=>model.lines.indexOf(l)));
  const degree=model.lines.map((_,i)=>configs.filter(f=>f.includes(i)).length);
  const tables=configs.map(ids=>{
    const lines=ids.map(i=>model.lines[i]);
    const shared=edges.map(([a,b])=>lines[a].find(p=>lines[b].includes(p)));
    const values=new Int8Array(256);
    for(let code=0;code<256;code++) {
      const mask=ids.map((_,v)=>{
        const mark=(code>>(2*v))&3;
        if(!mark)return 0;
        const local=stars[v].findIndex(e=>shared[e]===lines[v][mark-1]);
        assert.ok(local>=0);
        return 7^(1<<local);
      });
      let complete=0,bad=false;
      for(let e=0;e<64;e++) {
        const sel=stars.filter((ss,v)=>{
          const t=ss.reduce((j,s,i)=>j+(((e>>s)&1)<<i),0);
          return t===0 || t===mask[v];
        }).length;
        if(sel===3){bad=true;break;}
        if(sel===4)complete++;
      }
      assert.ok(bad||complete===1||complete===2);
      values[code]=bad?-1:complete-1;
    }
    return {ids,values};
  });
  return {degree,tables};
}
function eliminationOrder(factors,n) {
  const adj=range(n).map(()=>new Set()), order=[];
  for(const f of factors)for(const x of f.ids)for(const y of f.ids)if(x!==y)adj[x].add(y);
  while(order.length<n){
    const v=range(n).filter(x=>!order.includes(x)).sort((a,b)=>adj[a].size-adj[b].size||a-b)[0];
    const next=[...adj[v]];
    for(const x of next){adj[x].delete(v);for(const y of next)if(x!==y)adj[x].add(y);}
    order.push(v);
  }return order;
}
// Marginalize over the four choices for each physical line. Each factor
// is indexed in base four, and uses minus infinity for a forbidden row.
function maximum(local,reward,penalty,unmarked=[]) {
  const {degree,tables}=local;
  let fs=tables.map(f=>({ids:f.ids,val:Int16Array.from(f.values,v=>v<0?forbidden:-penalty*v)}));
  for(const [i,d] of degree.entries())fs.push({ids:[i],val:[0,...Array(3).fill(unmarked.includes(i)?forbidden:reward(i,d))]});
  const order=eliminationOrder(fs,26), decisions=[];
  for(const v of order){
    const incident=fs.filter(f=>f.ids.includes(v)), sep=[...new Set(incident.flatMap(f=>f.ids).filter(i=>i!==v))].sort((a,b)=>a-b);
    fs=fs.filter(f=>!f.ids.includes(v));
    const size=4**sep.length, val=new Int16Array(size), pick=new Uint8Array(size);
    const index=incident.map(f=>({val:f.val,off:f.ids.map(x=>sep.indexOf(x)),
      change:4**f.ids.indexOf(v)}));
    for(let w=0;w<size;w++){
      const base=index.map(f=>f.off.reduce((a,s,j)=>a+(s<0?0:((w>>(2*s))&3)*4**j),0));
      let best=forbidden,bestMark=0;
      for(let mark=0;mark<4;mark++){
        let total=0;
        for(let j=0;j<index.length;j++){const value=index[j].val[base[j]+mark*index[j].change];
          if(value<=forbidden){total=forbidden;break;}total+=value;}
        if(total>best){best=total;bestMark=mark;}
      }val[w]=best;pick[w]=bestMark;
    }
    decisions.push({v,sep,pick});fs.push({ids:sep,val});
  }
  const marks=new Uint8Array(26);
  for(const {v,sep,pick} of decisions.reverse()){
    const i=sep.reduce((a,x,j)=>a+marks[x]*4**j,0);marks[v]=pick[i];
  }
  const ds=tables.map(f=>f.values[f.ids.reduce((a,x,j)=>a+marks[x]*4**j,0)]);
  assert.ok(ds.every(d=>d>=0));
  const r=marks.filter(Boolean).length, h=degree.filter((d,i)=>d===3&&marks[i]).length,D=ds.reduce((a,b)=>a+b,0);
  const value=fs.reduce((a,f)=>a+f.val[0],0);
  assert.equal(value,degree.reduce((a,d,i)=>a+(marks[i]?reward(i,d):0),0)-penalty*D);
  return {value,marks:[...marks],r,h,D};
}
if(require.main===module){
  const result=models.map((model,i)=>{
    const local=sourceFactors(model);
    const total=maximum(local,()=>1,1);
    const high=i===0?maximum(local,(_,d)=>d===3?3:0,2):null;
    assert.equal(total.value,i===0?22:25);
    if(high)assert.equal(high.value,33);
    const sharp={};
    if(i===0) {
      const missing=range(26).filter(v=>!total.marks[v]);
      const {choose}=require('./pasch-cone-fillings.cjs');
      for(let k=0;k<=4;k++)for(const omit of choose(missing,k)) {
        const w=maximum(local,()=>101,100,omit);
        if(w.r-w.D===22&&!sharp[w.r])sharp[w.r]={r:w.r,D:w.D,marks:w.marks};
        if(w.r===26-k)break;
      }
      assert.deepEqual(Object.keys(sharp),['22','23','24','25','26']);
    }
    return {maximumMarkedMinusDouble:total,maximumTripleHighMinusTwoDouble:high,sharp};
  });
  console.log(JSON.stringify(result,null,2));
}
module.exports={sourceFactors,maximum};
