"use strict";
function isqrt(n) {
  if (n < 0n) throw new RangeError("negative radicand");
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (x + n / x) / 2n;
    if (next >= x) return x;
    x = next;
  }
}
function lowerBound(rows,scale=10n**18n){
function up(n){const t=isqrt(n);return t*t===n?t:t+1n;}
let units=0n;
for(const [v] of rows){const n=BigInt(v);if(n<=0n)continue;
const t=n*(n+1n),s2=scale*scale;
units+=(2n*s2)/(up(s2*t)+up(s2*(t+2n)));
}
return {scale:String(scale),units:String(units),certifiedLower:units/scale+"."+String(units%scale).padStart(String(scale).length-1,"0")};
}
if(require.main===module)process.stdout.write(JSON.stringify(lowerBound(require("./w125-index-pairs.json")),null,2)+"\n");
