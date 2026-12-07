"use strict";
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function fraction(a,b){const d=gcd(a,b);return [a/d,b/d];}
function bestBound(num,den) {
  const n=BigInt(num),d=BigInt(den);
  let best=[0n,1n], witness;
  for(let t=699;t<=999;t++) {
    const m=BigInt(t);
    // c=30/43, b=t/1000. Lower-bound log(b/c) by 1-c/b.
    const top=43n*m-30000n, bot=43n*m;
    let pn=30000n,pd=bot;
    for(let j=1;j<=65;j++){
      pn*=top; pd*=bot*BigInt(j);
      if(j<2)continue;
      const s=BigInt(j-1);
      const gain=d*s*(1000n-m)-1000n*n;
      if(gain<=0n)continue;
      const a=pn*gain,b=pd*d*s*1000n;
      if(a*best[1]>best[0]*b){best=[a,b];witness={upperThousandths:t,count:j};}
    }
  }
  if(!witness)throw Error("no positive coefficient");
  let power=0,scale=1n;while(best[0]*scale<best[1]){power++;scale*=10n;}
  const [a,b]=fraction(...best);
  return {kappa:[num,den],...witness,atLeastTenToTheMinus:power,numerator:String(a),denominator:String(b)};
}
const rows=[[0,1],[1,4],[1,2],[1,1],[2,1],[4,1],[10,1]].map(k=>bestBound(...k));
console.log(JSON.stringify(rows,null,2));
