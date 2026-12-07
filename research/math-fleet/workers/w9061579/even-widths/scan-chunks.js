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
function triangular(n) { return n * (n + 1n) / 2n; }
function indexOfTriangle(a) {
  const s = 8n * a + 1n;
  const r = isqrt(s);
  return r * r === s ? (r - 1n) / 2n : null;
}
function difference(a) {
  const s = String(a);
  let v = "";
  for (let i = 1; i < s.length; i++) v += Math.abs(s.charCodeAt(i) - s.charCodeAt(i - 1));
  return BigInt(v || "0");
}

function fastCounts(h, rows, minimum, maximum, control={}) {
  const width=10000, q=10n ** BigInt(h/2), scale=q*q;
  const threshold=control.fromZero?0n:10n**23n;
  const mod=3*5*7*11*13*17*19;
  const allowed=new Uint8Array(mod);
  for(let j=1,t=0;j<=mod;j++){allowed[t]=1;t=(t+j)%mod;}
  const leading=new Int32Array(width), final=new Int32Array(width), inside=new Int32Array(width), topInside=new Int32Array(width);
  const lowOK=new Uint8Array(width);
  for(let z=0;z<width;z++){
    const a=Math.floor(z/1000), b=Math.floor(z/100)%10, c=Math.floor(z/10)%10, d=z%10;
    leading[z]=a; final[z]=d;
    inside[z]=100*Math.abs(a-b)+10*Math.abs(b-c)+Math.abs(c-d);
    topInside[z]=z>=1000?inside[z]:z>=100?10*Math.abs(b-c)+Math.abs(c-d):z>=10?Math.abs(c-d):0;
    const y=inside[z]%100;
    // 8y+1 being a square modulo 25 is necessary at all widths tested here.
    for(let t=0;t<25;t++){if((t*t-8*y-1)%25===0){lowOK[z]=1;break;}}
  }
  const W=BigInt(width);
  function limbs(x){const ds=[];do{ds.push(Number(x%W));x/=W;}while(x>0n);return ds;}
  function integer(ds){let a=0n;for(let j=ds.length-1;j>=0;j--)a=a*W+BigInt(ds[j]);return a;}
  const powers=[1], tables=[];
  function tableAt(pos){
    if(tables[pos])return tables[pos];
    while(powers.length<=pos)powers.push((powers.at(-1)*width)%mod);
    const t=new Int32Array(10*width);
    for(let d=0;d<10;d++)for(let u=0;u<width;u++)t[d*width+u]=((1000*Math.abs(d-leading[u])+inside[u])*powers[pos])%mod;
    tables[pos]=t;return t;
  }
  function valueAt(ds,tablesForLength){
    const last=ds.length-1;
    let acc=(topInside[ds[last]]*powers[last])%mod;
    for(let i=0;i<last;i++)acc+=tablesForLength[i][final[ds[i+1]]*width+ds[i]];
    return acc%mod;
  }
  let scanned=0, rootsTested=0;const hits=[];const sectors=[];
  for(const [ns] of rows){
    const n=BigInt(ns), a=triangular(n);
    if(!n||a<minimum||a>=maximum||4n*n+2n>=7n*q)continue;
    const lo=a*scale>threshold?a*scale:threshold, hi=(a+1n)*scale-1n;
    if(lo>hi)continue;
    const floor=(isqrt(8n*lo+1n)-1n)/2n;
    const first=floor+(triangular(floor)<lo?1n:0n),last=(isqrt(8n*hi+1n)-1n)/2n;
    const len=Number(last-first+1n);
    if(len<=0)continue;
    if(!Number.isSafeInteger(len)||!Number.isSafeInteger(scanned+len))throw Error("Use smaller sectors for exact counters");
    const val=limbs(triangular(first)), step=limbs(first);
    // hi may cross a limb boundary. Reserve every possible lookup table in advance.
    const needed=limbs(hi).length, lut=[];
    for(let p=0;p<needed;p++)lut.push(tableAt(p));
    let squareTests=0;
    for(let t=0;t<len;t++){
      if((val.length===1&&val[0]<1000)||lowOK[val[0]]){
        if(allowed[valueAt(val,lut)]){
          squareTests++;const v=integer(val),d=difference(v),j=indexOfTriangle(d);
          if(j!==null){
            const m=first+BigInt(t);
            if(triangular(m)!==v||v/scale!==a)throw Error("Hit replay failed");
            hits.push([a,v,n,m,d,j].map(String));
          }
        }
      }
      if(t+1===len)break;
      let i=0;
      while(i<step.length&&step[i]===width-1){step[i++]=0;}
      if(i<step.length)step[i]++;else step.push(1);
      let carry=0;
      for(i=0;i<step.length||carry;i++){
        let u=(val[i]||0)+(step[i]||0)+carry;
        if(u>=width){u-=width;carry=1;}else carry=0;
        val[i]=u;
      }
    }
    if(integer(val)!==triangular(last)||integer(step)!==last)throw Error("End-of-range replay failed");
    scanned+=len;rootsTested+=squareTests;sectors.push([ns,String(first),String(last),len,squareTests]);
  }
  return {h,minimumParent:String(minimum),maximumParentExclusive:String(maximum),lowerChild:String(threshold),scanned,rootsTested,sectors,hits};
}

if (require.main === module) {
  const rows = require("./w125-index-pairs.json");
  const [h, minimum, maximum] = process.argv.slice(2);
  if (!h || !minimum || !maximum || ![14, 16, 18, 20, 22].includes(Number(h))) {
    throw new Error("Usage: node scan-chunks.js <even width 14..22> <minimum parent> <exclusive maximum parent>");
  }
  const result = fastCounts(Number(h), rows, BigInt(minimum), BigInt(maximum));
  process.stdout.write(JSON.stringify(result) + "\n");
}
