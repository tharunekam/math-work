'use strict';

function enumerate(A,h,action){
  function step(rest,first,sum,tuple){
    if(!rest){action(sum,tuple);return;}
    for(let i=first;i<A.length;i++){tuple.push(i);step(rest-1,i,sum+A[i],tuple);tuple.pop();}
  }
  step(h,0,0,[]);
}
function audit(h,limit){
  let cases=0,strictCases=0,minimumMargin=null;
  function test(A,increment=false){
    const old=new Map(),point=new Map();let eligible=true,strict=true;
    enumerate(A,h,(sum,indices)=>{if(indices[0]===indices.at(-1)){point.set(sum,indices[0]);return;}
      if(old.has(sum))eligible=false;else old.set(sum,indices.slice());});
    if(!eligible)return false;
    if(!increment)return true;
    cases++;
    const next=new Map();
    for(const [sum,i]of point)if(old.has(sum)){
      strict=false;const j=old.get(sum).at(-1);if(j<=i)throw Error('no larger witness');next.set(i,j);}
    if(strict)strictCases++;
    const chosen=[],blocked=new Set();
    for(let i=0;i<A.length;i++){
      if(!blocked.has(i)){chosen.push(A[i]);if(next.has(i))blocked.add(next.get(i));}
      const margin=2*chosen.length-(i+1);if(margin<0)throw Error('prefix not half');
      minimumMargin=minimumMargin===null?margin:Math.min(margin,minimumMargin);
    }
    const outcomes=new Set();enumerate(chosen,h,(sum)=>{if(outcomes.has(sum))throw Error('retained collision');outcomes.add(sum);});
    return true;
  }
  function visit(A,start){test(A,true);for(let x=start;x<=limit;x++){A.push(x);if(test(A))visit(A,x+1);A.pop();}}
  visit([0],1);return {order:h,diameter:limit,eligibleRows:cases,ordinaryRows:strictCases,
    rowsWithDiagonalViolation:cases-strictCases,minimumTwiceKeptMinusPrefix:minimumMargin};
}
function verify(){return {command:'node verify_nonconstant_sum_thinning.js',orders:[
  audit(2,18),audit(3,28),audit(4,24),audit(5,24)]};}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
