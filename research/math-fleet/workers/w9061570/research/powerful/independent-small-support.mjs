import { readFileSync } from "node:fs";
import assert from "node:assert/strict";

export function evenSquareTail(smallMax,firstExponent) {
  if(!Number.isInteger(smallMax)||smallMax<7||smallMax>200||firstExponent<2||firstExponent>26)throw Error("bad scope");
  const small=[];for(let n=3;n<=smallMax;n+=2){
    if(n===5)continue;let ok=true;for(let j=3;j*j<=n;j+=2)if(n%j===0){ok=false;break;}
    if(ok)small.push(n);
  }
  const D=n=>10n**BigInt(String(n).length),qMax=15000000;
  const gain=Array.from({length:small.length+1},(_,i)=>{
    let n=1n,d=1n;for(const p of small.slice(i)){const w=10n*D(p),v=BigInt(p*p);
      if(w>v){n*=w;d*=v;}}
    return [n,d];
  });
  const tabs=small.map(p=>Array.from({length:25},(_,j)=>{
    const e=j+2,v=BigInt(p)**BigInt(e),w=D(p)*D(e),c=BigInt(String(p)+e);return [v,w,c];}));
  const moduli=[37*41*43,47*53*59];
  const square=moduli.map(m=>{const table=new Uint8Array(m);
    for(let r=0;r<m;r++)table[(r*r)%m]=1;return table;});
  const squareRoot=n=>{let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
    for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}};
  const result={smallMax,firstExponent,prefixes:0,widths:0,residue_survivors:0,
    square_discriminants:0,integer_terminals:0,fixed:[]};
  function test(F,C,last){
    const max=Number((100n*(C+1n)-1n)/F);
    if(max<=last)return;
    if(max>qMax)throw Error("absolute powerful width budget failed");
    result.prefixes++;
    for(let w=String(last+1).length;w<=String(max).length;w++){
      const d=10**w,l=Math.max(last+1,d/10),h=Math.min(max,d-1);
      if(l>h)continue;
      const lo=BigInt(l),hi=BigInt(h),target=10n*C*BigInt(d)+2n;
      if(F*lo*lo-10n*lo>target||F*hi*hi-10n*hi<target)continue;
      result.widths++;
      const H=100n+4n*F*target;
      if(moduli.some((m,j)=>!square[j][Number(H%BigInt(m))]))continue;
      result.residue_survivors++;
      const root=squareRoot(H);if(root*root!==H)continue;
      result.square_discriminants++;
      const den=2n*F;if((root+10n)%den)continue;
      const q=(root+10n)/den;
      if(q<lo||q>hi||F*q*q!==10n*C*BigInt(d)+10n*q+2n)throw Error("quadratic reconstruction");
      result.integer_terminals++;
      if(q%2n===0n||q%5n===0n)continue;
      let prime=true;for(let k=3n;k*k<=q;k+=2n)if(q%k===0n){prime=false;break;}
      if(prime)result.fixed.push([String(F),String(C),String(q),String(F*q*q)]);
    }
  }
  function walk(i,F,C,last) {
    const [n,d]=gain[i];if(100n*(C+1n)*n<=BigInt(last+1)*F*d)return;
    test(F,C,last);
    for(let j=i;j<small.length;j++){
      for(const [power,width,block]of tabs[j])walk(j+1,F*power,C*width+block,small[j]);
    }
  }
  walk(0,2n**BigInt(firstExponent),BigInt("2"+firstExponent),2);
  return result;
}

const receipt=JSON.parse(readFileSync(new URL("./even-powerful-receipt.json",import.meta.url)));
const actual=Array.from({length:25},(_,i)=>evenSquareTail(31,i+2));
assert.deepEqual(actual,receipt.small_support_independent);
console.log(JSON.stringify(actual));
