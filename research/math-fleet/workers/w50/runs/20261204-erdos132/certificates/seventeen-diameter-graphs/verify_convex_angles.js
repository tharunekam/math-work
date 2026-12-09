'use strict';
const {radial,ordinal,perimeter,testPrincipal,mixed,gram,branch,congruentFrames,circlePtolemyCheck}=require('./verify_twelve_strong.js');
const {absoluteQuartets,diameterOrbits}=require('./verify_lower_endpoints.js');
const {angleTest}=require('./convex-angle-order.js');
const {centeredCircles}=require('./endpoint-centered-circles.js');
function grade(order,graphs,bits,limit,exact=true){
  const factor=2*order-11;
  if(!(order*order*49>484*(factor+1)))throw Error('invalid perimeter bound');
  const frames=congruentFrames(ordinal(bits,96,radial),5);
  const circles=centeredCircles(order),angles=angleTest(order,5,exact);
  const primary=testPrincipal(perimeter(factor)),cache=new Map(),ptolemy=new Map();
  function prop(arg){
    let seed=arg.seed;
    for(;;){
      const result=frames({...arg,seed});
      if(!result.ok)return result;
      const domains=result.domains.slice(),rim=circles(domains,result.circles||[]);
      if(rim.rule)return {ok:false,rule:rim.rule};
      if(rim.changed){seed=domains;continue;}
      const why=angles(domains,rim.circles)||circlePtolemyCheck(order,domains,rim.circles,ptolemy);
      if(why)return {ok:false,rule:why};
      return {...result,domains,circles:rim.circles};
    }
  }
  const check=(m,d,c,g)=>mixed(m,d,c,primary,g);
  return graphs.map(g=>{
    const a=prop({m:order,w:g.w});
    if(!a.ok)return {edges:g.w,closed:true,root:a.rule};
    const b=check(order,a.domains,cache,gram);
    if(b)return {edges:g.w,closed:true,root:b};
    return {edges:g.w,...branch(order,{g,domains:a.domains},limit,prop,check,gram,cache)};
  });
}
module.exports={grade};
if(require.main===module){
  const [order,limit,offset=0,count=Infinity]=process.argv.slice(2).map(Number);
  if(![7,8,9,10].includes(order)||!Number.isInteger(limit)||limit<=0)throw Error('expected order 7–10 and positive node budget');
  const [q]=absoluteQuartets([2*order-11]),{records}=diameterOrbits(order);
  const rows=grade(order,records.slice(offset,offset+count),q.bits,limit);
  console.log(JSON.stringify({order,limit,offset,rows}));
}
