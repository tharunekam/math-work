import {readFileSync} from "node:fs";
function scanFused(fixture,lower,upper,options={}) {
 const C=278460, lo=lower===0n?0:Number((lower-1n)/BigInt(C)), hi=Number((upper-1n)/BigInt(C));
 if(!Number.isSafeInteger(hi)||hi<=lo)throw Error("empty or inexact interval");
 const tests=fixture.masks.map(row=>{let bits=BigInt(row.mask),m=row.m,ok=Uint8Array.from({length:m},(_,i)=>Number((bits>>BigInt((C*i+1)%m))&1n));return {m,ok,n:ok.reduce((a,b)=>a+b,0)}});
 tests.sort((a,b)=>a.n*b.m-b.n*a.m);
 let H=1,res=[0];const wheel=options.wheel||[23,43,19,29,47];
 for(const q of wheel){const test=tests.find(z=>z.m===q),newRes=[];for(const r of res)for(let j=0;j<q;j++){let v=H*j+r;if(test.ok[v%q])newRes.push(v)}H*=q;res=newRes}
 const first=Math.floor(lo/H),last=Math.floor(hi/H),width=last-first+1,mask=(1n<<BigInt(width))-1n;
 const tail=tests.filter(z=>!wheel.includes(z.m)).map(({m,ok})=>{
   const reps=Math.ceil(width/m),rep=((1n<<BigInt(reps*m))-1n)/((1n<<BigInt(m))-1n);
   const patterns=Array.from({length:m},(_,a)=>{let p=0n;for(let j=0;j<m;j++)if(ok[(a+(H%m)*j)%m])p|=1n<<BigInt(j);return p*rep&mask});
   return {m,base:(first%m)*(H%m)%m,patterns};
 });
 const groups=fixture.groups.map(g=>{const bits=new Uint8Array(g.m);for(const [k] of g.rows)bits[k]=1;return {m:g.m,bits}});
 let starts=0,owned=0,check=0,hard=[];
 for(const r of res){
   let bits=mask;
   for(const z of tail){bits &= z.patterns[(r+z.base)%z.m];if(bits===0n)break}
   if(bits===0n)continue;
   // Emit occupied positions by reading 32-bit limbs only once. Conversion to
   // hexadecimal avoids rescanning a very wide integer for every set bit.
   let digits=bits.toString(16),end=digits.length;
   for(let off=0;end>0;off+=32,end-=8){
     let word=parseInt(digits.slice(Math.max(0,end-8),end),16)>>>0;if(!word)continue;
     while(word){let pos=31-Math.clz32(word&-word);word=(word&(word-1))>>>0;
       const k=r+H*(first+off+pos);
       if(k<=lo||k>hi)continue;
       starts++;let yes=false;
       for(const g of groups){check++;if(g.bits[k%g.m]){yes=true;break}}
       if(yes)owned++;else hard.push(k);
     }
   }
 }
 hard.sort((a,b)=>a-b);for(let j=1;j<hard.length;j++)if(hard[j]<=hard[j-1])throw Error("duplicate");
 return {lower:String(lower),upper:String(upper),starts,owned,groupChecks:check,hard};
}
const [fixturePath,beginText,endText]=process.argv.slice(2);
const fixture=JSON.parse(readFileSync(fixturePath,"utf8")),begin=Number(beginText),end=Number(endText);
if(!Number.isInteger(begin)||!Number.isInteger(end)||begin<0||begin>=end||end>100)throw Error("expected 0<=begin<end<=100");
for(let i=begin;i<end;i++)console.log(JSON.stringify(scanFused(fixture,BigInt(i)*10n**18n,BigInt(i+1)*10n**18n,{wheel:[23,43,19,29,47,59]})));
