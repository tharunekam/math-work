'use strict';
// Enumerate each distinct rational affine obstruction, with all coefficients
// scaled by six. The denominator is then implicit and equivalent forms agree.
function census(m) {
  if(!Number.isSafeInteger(m)||m<1||m>14)throw Error('expected 1 <= m <= 14');
  function multisets(k,lo=0){
    if(k===0)return [[]];
    const out=[];for(let i=lo;i<m;i++)for(const t of multisets(k-1,i))out.push([i,...t]);
    return out;
  }
  const forms=new Map(),s=multisets(3);
  for(let k=1;k<=3;k++) for(const p of s)for(const n of multisets(3-k)){
    const v=Array(m).fill(0),d=6/k;for(const i of p)v[i]+=d;for(const i of n)v[i]-=d;
    forms.set(v.join(','),v);
  }
  const perSupport=Array(6).fill(0),values=new Set();
  const digits=Array.from({length:m},(_,i)=>64n**BigInt(i)),offset=18n*digits.at(-1);
  const old=digits.map(t=>offset+6n*t);
  function b3(a){const seen=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)
    for(let l=j;l<a.length;l++){const z=a[i]+a[j]+a[l];if(seen.has(z))return false;seen.add(z);}return true;}
  if(!b3(old))throw Error('witness old row is not B3');
  for(const v of forms.values()){
    const size=v.filter(x=>x!==0).length;perSupport[size]++;
    const x=offset+v.reduce((a,b,i)=>a+BigInt(b)*digits[i],0n);
    if(x<0n||values.has(x))throw Error('the sharpness witness identified two obstructions');
    values.add(x);
    if(!old.includes(x)&&b3([...old,x]))throw Error('claimed obstruction admitted a new point');
  }
  function choose(n,r){if(n<r)return 0;let q=1;for(let j=1;j<=r;j++)q=q*(n+1-j)/j;return q;}
  const coefficients=[0,1,9,19,20,10],expected=coefficients.map((a,i)=>a*choose(m,i));
  if(perSupport.join()!==expected.join())throw Error('symbolic support count differs');
  return {m,forbiddenIncludingOld:values.size,perSupport,old:old.map(String),
    smallest:String([...values].reduce((a,b)=>a<b?a:b)),largest:String([...values].reduce((a,b)=>a>b?a:b))};
}
if(typeof require!=='undefined'&&require.main===module){
  console.log(JSON.stringify(Array.from({length:Number(process.argv[2]??10)},(_,i)=>census(i+1)),null,2));
}
if(typeof module!=='undefined')module.exports={census};
