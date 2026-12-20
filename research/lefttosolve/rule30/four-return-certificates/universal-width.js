"use strict";
function universallyWhiteWidth(rank) {
  if (!Number.isInteger(rank)||rank<0||rank>48) throw Error("Use rank 0 through 48");
  let next=0, crossings=0;
  while (next<rank) {
    crossings++;
    next+=2**next;
  }
  return 1+rank-Math.floor(crossings/2);
}
function run(last=12) {
  if (!Number.isInteger(last)||last<0||last>14) throw Error("Use rank 0 through 14");
  const checks=[];
  for (let rank=0;rank<=last;rank++) {
    const lag=2**rank,sites=universallyWhiteWidth(rank),mask=2**sites-1;
    const history=new Uint32Array(lag);
    let starts=0;
    for (let word=1;word<=mask;word+=2) {
      starts++;
      let a=0,b=word;
      for (let t=0;t<2*lag;t++) {
        if (t<lag) history[t]=a;
        else if (a!==history[t-lag]) throw Error("First track differs across the lag");
        a=(a^((a|b)<<1))&mask;
        b=(b^(a|(b<<1)))&mask;
      }
      if (a!==0||b!==word) throw Error("Full pair did not return at twice the lag");
    }
    checks.push({rank,sites,starts,pairedTicksPerStart:2*lag});
  }
  return checks;
}
module.exports={run,universallyWhiteWidth};
if (require.main===module) console.log(JSON.stringify(run(),null,2));
