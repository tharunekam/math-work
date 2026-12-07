"use strict";
const fs = require("node:fs");
const path = require("node:path");

function replay(ps) {
  let floor=43, remaining=46, threes=2, scale=2n**24n, support=[13,19,31,43];
  let firstTerminal=null;
  let n=8388608n, d=8889777n;
  for (const p of ps) {
    if (!Number.isSafeInteger(p) || p<=floor || !remaining) throw Error("Invalid ordered prime");
    for(let f=2; f*f<=p; f+=(f===2?1:2)) if(p%f===0)throw Error("Composite successor");
    let rem=p+1, k=0, j=0;
    while(rem%2===0){rem/=2;k++;}
    while(rem%3===0){rem/=3;j++;}
    if(k===0||j>threes)throw Error("Unavailable scalar");
    if(rem!==1&&!support.includes(rem))throw Error("Unavailable factor");
    if(2n**BigInt(k)*3n**BigInt(j)*BigInt(rem)!==BigInt(p+1))throw Error("Wrong recipe");
    support=support.filter(q=>q!==rem);
    support.push(p);
    scale<<=BigInt(k);
    floor=p; threes-=j; remaining--;
    n*=BigInt(p+1); d*=BigInt(p);
    const twiceK=6n*3n**BigInt(threes)*support.reduce((a,q)=>a*BigInt(q),1n);
    if(n*twiceK!==d*scale)throw Error("Endpoint ratio mismatch");
    if(firstTerminal===null && scale>=twiceK)firstTerminal=p;
  }
  if(remaining!==0||threes!==0)throw Error("Incomplete full-fuel word");
  return {strict_at_all_prefixes:firstTerminal===null,first_terminal_prime:firstTerminal,
          final_floor:floor,final_scale:String(scale),final_support:support,
          cross_product_ratio:[String(n),String(d)]};
}

function check(data) {
  const out=data.at.fullHistories.map(({ps,nonterminal,ratio},i)=>{
    const result=replay(ps);
    if(result.strict_at_all_prefixes!==nonterminal || result.cross_product_ratio.some((v,j)=>v!==ratio[j]))
      throw Error("Forest optimization and forward replay disagree");
    return {word_number:i+1,...result};
  });
  if(out.length!==5||out.filter(r=>r.strict_at_all_prefixes).length!==3)throw Error("Wrong count");
  return out;
}
if(require.main===module){
  const input=JSON.parse(fs.readFileSync(path.join(__dirname,"single-input-result.json"),"utf8"));
  console.log(JSON.stringify(check(input),null,2));
}
module.exports={replay,check};
