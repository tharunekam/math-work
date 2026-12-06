"use strict";
// Enumerate inventories by largest short side. Two distinct rectangles of
// short sides j and k cannot fit in a square of side s if j+k>s.
function candidates(side,allowed,visit) {
  const target=side*side,eligible=allowed.filter(k=>k+1<=side).sort((a,b)=>a-b);
  let found=0;
  for(const large of eligible){
    const rem=target-large*(large+1);
    if(rem<0)continue;
    const values=eligible.filter(k=>k<large&&k+large<=side);
    const keep=(1n<<BigInt(rem+1))-1n,dp=[1n];
    for(const k of values){const d=dp.at(-1);dp.push((d|(d<<BigInt(k*(k+1))))&keep);}
    const chosen=[large];
    function dfs(i,v){
      if(v===0){found++;visit(chosen.slice().sort((a,b)=>a-b));return;}
      if(i===0||!(dp[i]>>BigInt(v)&1n))return;
      const k=values[i-1],area=k*(k+1);
      dfs(i-1,v);
      if(area<=v){chosen.push(k);dfs(i-1,v-area);chosen.pop();}
    }
    dfs(values.length,rem);
  }
  return found;
}
module.exports={candidates};