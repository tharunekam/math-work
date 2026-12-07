'use strict';
const {models}=require('./pasch-cone-fillings.cjs');
const assert=require('node:assert/strict');
const pts=Array.from({length:13},(_,i)=>i);
// Construct every five-point image of a marked pencil directly from the two
// physical tables. Verify the two incidences used in the paper proof as part
// of the full three-reflection pattern, at both unmarked vertices.
function ordinaryActions(model) {
  let checked=0;
  for(const line of model.lines){
    const u=pts.filter(x=>!line.includes(x));
    const generators=line.map(c=>u.map(x=>u.indexOf(model.op[c][x])));
    for(let root=1;root<10;root++){
      const mate=Array(10).fill(-1),todo=[0];mate[0]=root;
      let consistent=true;
      for(let i=0;i<todo.length;i++){
        for(const g of generators){
          const x=todo[i],y=g[x],v=g[mate[x]];
          if(mate[y]===-1){mate[y]=v;todo.push(y)}
          else if(mate[y]!==v)consistent=false;
        }
      }
      if(!consistent||mate.some((v,x)=>v===x||mate[v]!==x))continue;
      const reps=mate.map((_,x)=>x).filter(x=>x<mate[x]);
      const quotient=generators.map(g=>reps.map(x=>reps.indexOf(Math.min(g[x],mate[g[x]]))));
      const fixed=quotient.map(g=>g.map((y,x)=>y===x?x:-1).filter(x=>x>=0));
      if(fixed.some(f=>f.length!==1))continue;
      const marked=fixed.map(f=>f[0]);
      assert.equal(new Set(marked).size,3);
      for(const t of [0,1,2,3,4].filter(x=>!marked.includes(x))){
        const z=[0,1,2,3,4].find(x=>!marked.includes(x)&&x!==t);
        let solutions=0;
        for(let p=0;p<3;p++)for(let q=0;q<3;q++){
          if(p===q)continue;
          const r=3-p-q, P=marked[p], Q=marked[q], R=marked[r];
          if(quotient[p][t]===Q&&quotient[q][t]===R&&quotient[r][t]===z&&
             quotient[p][R]===z&&quotient[q][P]===z&&quotient[r][P]===Q)
            solutions++;
        }
        assert.equal(solutions,1);
        checked++;
      }
    }
  }
  return checked;
}
function rows(model, pivot, special, keep=false) {
  const other = special===13?14:13;
  const triples=[], out=[];
  const counts={matchings:0,injections:0,consistent:0};
  function visit(pool){
    if(!pool.length){counts.matchings++; oriented(0,0,Array(13).fill(-1),[]);return}
    const p=pool[0];
    for(let j=1;j<pool.length;j++){
      const q=pool[j];triples.push([p,q,model.op[p][q]]);
      visit(pool.filter(v=>v!==p&&v!==q));triples.pop();
    }
  }
  function oriented(idx,used,f,chains){
    if(idx<6){
      const [p,q,r]=triples[idx];
      for(const [x,y] of [[p,q],[q,p]]){
        const bit=(1<<y)|(1<<r);
        if(used&bit)continue;
        f[x]=y; f[y]=r; chains.push([x,y,r]);
        oriented(idx+1,used|bit,f,chains);
        chains.pop();f[x]=f[y]=-1;
      }
      return;
    }
    counts.injections++;
    const mat=new Int8Array(13*15).fill(-1);
    const lab=new Int8Array(15*15).fill(-1);
    function edge(c,a,b){
      if(a<0||b<0)return false;
      if((mat[15*c+a]!==-1&&mat[15*c+a]!==b)||(mat[15*c+b]!==-1&&mat[15*c+b]!==a))return false;
      if(lab[15*a+b]!==-1&&lab[15*a+b]!==c)return false;
      mat[15*c+a]=b;mat[15*c+b]=a;
      lab[15*a+b]=c;lab[15*b+a]=c;return true;
    }
    for(const c of pts)edge(c,c,c);
    edge(pivot,special,other);
    for(const [p,q,r] of chains){
      const z=(r===pivot)?other:f[r];
      if(z===p||z===q||z===r)return;
      if(!edge(r,p,q)||!edge(r,special,z)||!edge(p,special,q)||
        !edge(p,r,z)||!edge(q,special,r)||!edge(q,p,z))return;
    }
    counts.consistent++;
    if(keep)out.push({f:[...f],chains:chains.map(t=>[...t]),mat});
  }
  visit(pts.filter(v=>v!==pivot));
  return {counts,out};
}
if(require.main===module){
  const ordinaryUnmarkedVertices=models.map(ordinaryActions);
  assert.deepEqual(ordinaryUnmarkedVertices,[0,6]);
  const byModel=[];
  for(const [i,m] of models.entries()){
    const records=[];
    for(const pivot of pts){
      const r=rows(m,pivot,13);
      assert.equal(r.counts.matchings,10395);
      assert.equal(r.counts.consistent,0);
      records.push(r.counts.injections);
    }
    byModel.push(records);
  }
  console.log(JSON.stringify({ordinaryUnmarkedVertices,anchors:26,matchingsPerAnchor:10395,
    injectiveRowsByAnchor:byModel,consistentRows:0},null,2));
}
module.exports={rows};
