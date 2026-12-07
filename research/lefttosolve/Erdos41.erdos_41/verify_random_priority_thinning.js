"use strict";
function run(){
  const n=14;
  const records=[];
  for(let a=1;a<=n;a++)for(let b=a+1;b<=n;b++)for(let d=b+1;d<=n;d++){
    const e=b+d-a;if(e<=n) records.push({q:[a,b,d,e],balanced:4*a>=e,mask:(1<<(a-1))|(1<<(b-1))|(1<<(d-1))|(1<<(e-1))});
  }
  const all=(1<<n)-1;
  const orders=[Array.from({length:n},(_,i)=>i+1),Array.from({length:n},(_,i)=>n-i),[2,7,11,5,13,4,8,1,12,3,14,9,10,6]];
  let evenOddChecks=0, finalFourChecks=0, threeStrictExamples=0;
  for(const o of orders){
    const time=new Map(o.map((x,i)=>[x,i]));
    const es=records.map(h=>({...h,late:h.q.reduce((x,y)=>time.get(x)>time.get(y)?x:y)}));
    for(let raw=0;raw<=all;raw++){
      const rs=es.filter(e=>(e.mask&raw)===e.mask), balanced=rs.filter(x=>x.balanced);
      let prev=raw,p1=null;
      for(let r=1;r<=5;r++){
        let now=raw;
        for(const e of balanced){const k=1<<(e.late-1),others=e.mask^k;if((prev&others)===others)now&=~k;}
        if(r%2){
          if(now & ~prev)throw Error("odd inclusion");
          if(balanced.some(e=>(e.mask&now)===e.mask))throw Error("balanced collision");
          evenOddChecks++;
          let clean=now;
          for(const e of rs)if(!e.balanced&&(now&e.mask)===e.mask)clean&=~(1<<(e.q[3]-1));
          if(rs.some(e=>(e.mask&clean)===e.mask))throw Error("unbalanced veto");
          finalFourChecks++;
          if(r===1)p1=now;
          if(r===3 && now!==p1)threeStrictExamples++;
        }
        prev=now;
      }
    }
  }
  return {sites:n,order_count:orders.length,raw_subsets:all+1,quadruples:records.length,balanced_records:records.filter(r=>r.balanced).length,odd_layer_inclusion_and_independence_checks:evenOddChecks,post_veto_all_four_independence_checks:finalFourChecks,strict_depth_three_improvements:threeStrictExamples};
}
if(typeof module!=="undefined")module.exports={run};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));