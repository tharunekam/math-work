'use strict';

function checked(width,e,base) {
  const wordMod=1n<<BigInt(width),fullMod=4n*wordMod;
  const mask=(1n<<BigInt(width-e+1))-1n;
  let x=base;
  for (let i=0;i<=4098;++i) {
    const k=(x+3n)/4n;
    const z=(wordMod-k%wordMod)%wordMod;
    let coverage=0n;
    for (let t=0;t<e;++t) coverage|=z>>BigInt(t);
    if ((coverage&mask)!==mask||z<(1n<<4000n)) throw Error("bad word at "+i);
    const next=x*x%fullMod;
    if(i===4098&&next!==x) throw Error("orbit did not stabilize");
    x=next;
  }
  return {width,e,base:String(base),words:4099,fixedPoint:String(x)};
}

const targets = [
  {
    "base": "1238926361552897",
    "e": 22,
    "width": 4096
  },
  {
    "base": "93461639715357977769163558199606896584051237541638188580280321",
    "e": 26,
    "width": 4096
  },
  {
    "base": "10321",
    "e": 23,
    "width": 4096
  }
];
for (const {width,e,base} of targets) console.log(JSON.stringify(checked(width,e,BigInt(base))));
