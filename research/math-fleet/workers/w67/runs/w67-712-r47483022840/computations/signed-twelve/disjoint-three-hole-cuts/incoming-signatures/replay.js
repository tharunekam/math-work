"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {signatures}=require("./verify.js");
const {makePairChecker}=require("./independent.js");
function allHolePartitions(supported,accept){
  const selected=[];
  function visit(points){
    if(!points.length){accept(selected.slice());return;}
    for(let p=1;p<points.length;p++)for(let q=p+1;q<points.length;q++){
      const mask=(1<<points[0])|(1<<points[p])|(1<<points[q]);
      selected.push(mask);
      visit(points.filter(v=>!(mask&(1<<v))));
      selected.pop();
    }
  }
  visit(supported);
}
function replay(){
  const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"independent.json"),"utf8"));
  const configurations=signatures(),results=[];
  let cases=0,survivors=0;const roundHistogram={};
  for(let index=0;index<configurations.length;index++){
    const c=configurations[index],types=c.ts.concat(c.qs,c.ps),byType=types.map(r=>[r.degree,r.iso,r.t,r.q,r.p].join(","));
    const names=[...new Set(byType)],colors=byType.map(key=>names.indexOf(key));
    const supported=types.map((r,v)=>r.iso?-1:v).filter(v=>v>=0);
    const seen=new Set(),check=makePairChecker(types),group=[];
    allHolePartitions(supported,holes=>{
      const key=holes.map(h=>colors.filter((_,i)=>h&(1<<i)).sort((a,b)=>a-b).join(",")).sort().join("/");
      if(seen.has(key))return;seen.add(key);
      const result=check(holes);group.push(result);cases++;
      if(!result.excluded)survivors++;
      roundHistogram[result.iterations]=(roundHistogram[result.iterations]||0)+1;
    });
    results.push({index,results:group});
  }
  const totals={configs:configurations.length,markedIsomorphismClasses:cases,survivors,roundHistogram};
  assert.deepEqual({totals,results},expected);
  if(survivors)throw Error("surviving incoming-signature case");
  console.log(JSON.stringify(totals,null,2));
}
if(require.main===module)replay();
module.exports={replay};
