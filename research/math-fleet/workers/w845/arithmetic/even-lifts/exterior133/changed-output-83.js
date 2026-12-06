"use strict";

const fs=require("node:fs");
const {makeFlatCosetSolver}=require("../../escape135/flat-coset");
const {evenLifts}=require("../../escape135/even-lifts");
const {prepareEscape}=require("../../escape135/prepared-escape");
const comparison=require("../../seed135-signs.json").rows;
function prepareAffine(words,B,N){
  return prepareEscape(words,B,N,comparison,{earlyCut:68,middleCut:91,minimumMiddleDistance:4,distanceCut:105,minimumDistance:7});
}
const {signRows,product}=require("../../escape135/frozen-raw-search");

// Fix only the five odd rows through held. First list every flat output that
// can be their product times a unit series in x^2. Then enumerate all four
// even-factor lifts, including those realizing a different partial output.
function experiment(seed,request) {
  const {held,target=132,budget=35000,parts=1,shard=0}=request;
  if(!Number.isInteger(held)||held<67||held%2!==1||held>131||
     !Number.isInteger(target)||target<=held||target>=2*(held+1)||target>200||
     !Number.isSafeInteger(budget)||budget<1||
     !Number.isInteger(parts)||!Number.isInteger(shard)||parts<1||shard<0||shard>=parts)
    throw Error("invalid run parameters");
  const pending=request.ids ? new Set(request.ids.map(v=>v.join("/"))) : null;
  const sol=makeFlatCosetSolver(held);
  const odds=signRows(seed,held).filter((_,i)=>i%2===0);
  const q=sol.oddProduct(odds), half=Math.floor(held/2);
  const p4=Array(half+1).fill(0);
  p4[0]=1;
  for(let k=1;k<=4;++k)for(let n=k;n<=half;++n)p4[n]+=p4[n-k];
  const signature=(w,n)=>w.map((v,k)=>v.slice(0,Math.floor(n/(k+1)))).join("/");
  const groups=new Map(), outputs=[],capped=[],positives=[];
  let selected=0,covered=0,closed=0,visits=0;
  const coset=sol.solve(odds,flat=>{
    const output=outputs.length, g=[1];
    for(let m=1;m<=half;++m){
      let v=flat[2*m];
      for(let j=1;j<=m;++j) {
        v-=q[2*j]*g[m-j];
        if(!Number.isSafeInteger(v))throw Error("unsafe inverse-series arithmetic");
      }
      if(Math.abs(v)>p4[m]){outputs.push({exceeds_bound:m});return;}
      g.push(v);
    }
    let rank=0;
    const branch=evenLifts(seed,held,words=>{
      const index=rank++;
      if(index%parts!==shard || (pending && !pending.has([output,index].join("/"))))return;
      // Every raw lift is explored, even when it shares a previously studied prefix.
      ++selected;
      const key=signature(words,Math.min(22,target-held-1));
      if(!groups.has(key))groups.set(key,[]);
      groups.get(key).push({id:[output,index],words});
    },Infinity,g);
    outputs.push({even_lifts:branch});
  });
  for(const group of groups.values()){
    group.sort((a,b)=>{const x=signature(a.words,target-held-1),y=signature(b.words,target-held-1);
      return x<y?-1:x>y?1:0;});
    const solve=prepareAffine(group[0].words,held,target);
    for(const {id,words} of group){
      const r=solve(words,budget);
      visits+=r.visited;
      if(r.rows){
        if(product(signRows(r.rows,target),target).some(c=>Math.abs(c)>1))
          throw Error("invalid candidate");
        positives.push({id,rows:r.rows});break;
      } else if(r.complete)++closed;
      else capped.push(id);
    }
    if(positives.length)break;
  }
  return {request,coset,outputs,groups:groups.size,selected,covered,closed,visits,capped,positives};
}
module.exports={experiment};
if(require.main===module){
  const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows;
  const request=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
  console.log(JSON.stringify(experiment(seed,request)));
}
