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
function triangle(n){return n*(n+1n)/2n;}
function differenceWord(s){let d=0n;for(let i=1;i<s.length;i++)d=10n*d+BigInt(Math.abs(s.charCodeAt(i)-s.charCodeAt(i-1)));return d;}
function decomposition(c,k,t){
  const X=10n**BigInt(k), a=2n*c*c, b=c*(2n*t+1n), low=triangle(t);
  if(c<=0n||c%10n===0n||2n*c*X+t<=0n)throw Error("Invalid normalized center");
  const positive=b>=0n, top=positive?a:a-1n, fill=positive?"0":"9";
  const abs=b>=0n?b:-b, len=abs.toString().length, pow=10n**BigInt(len);
  if(len>=k||low.toString().length>=k)throw Error("Blocks require a leading run");
  const middle=(positive?b:pow+b).toString().padStart(len,"0");
  const topWord=top.toString(),boundary=BigInt(Math.abs(topWord.charCodeAt(topWord.length-1)-fill.charCodeAt(0)));
  const K10=10n*differenceWord(topWord)+boundary, B10=10n*differenceWord(fill+middle)+BigInt(middle.at(-1));
  const C=differenceWord("0"+low.toString());
  const D=differenceWord(triangle(2n*c*X+t).toString());
  if(10n*D!==K10*X**2n+B10*X+10n*C||B10<=0n||K10<=0n)throw Error("Block identity failed");
  // 8K=4K10/5. It is square iff 20K10 is an integer square.
  const q=isqrt(20n*K10);if(q*q===20n*K10)throw Error("Leading coefficient was square");
  return {K10:String(K10),B10:String(B10),C:String(C),D:String(D)};
}
function control(){
let tested=0;
for(let c=1n;c<40n;c++){if(c%10n===0n)continue;for(let k=5;k<=12;k++){for(let t=-50n;t<=50n;t++){decomposition(c,k,t);tested++;}}}
const examples=[[1,8,-3],[1,8,0],[5,8,-4],[5,8,2],[11,8,-50],[11,8,50]].map(([c,k,t])=>({c,k,t,...decomposition(BigInt(c),k,BigInt(t))}));
return {tested,examples};
}
if(require.main===module)process.stdout.write(JSON.stringify(control(),null,2)+"\n");
