'use strict';
const assert=require('node:assert/strict');
function validateSmith(){
 const V=Array.from({length:17},(_,i)=>i),Q=new Set([1,2,4,8,9,13,15,16]);
 const mod=(x,m)=>(x%m+m)%m;
 const inv=(v,m)=>{let r=m,s=v,a=0n,b=1n;while(s){const q=r/s;[r,s,a,b]=[s,r-q*s,b,a-q*b];}assert.equal(r,1n);return mod(a,m);};
 function valuation(v,p,h){if(v===0n)return h;let n=0;while(v%p===0n&&n<h){n++;v/=p;}return n;}
 function smith(d,p,h){const m=p**BigInt(h);
  const a=V.map(i=>V.map(j=>i===j?mod(d[i],m):BigInt(Number(Q.has((j-i+17)%17))))),out=[];
  for(let k=0;k<17;k++){
   let v=h,r=k,c=k;
   outer:for(let i=k;i<17;i++)for(let j=k;j<17;j++){let e=valuation(a[i][j],p,h);if(e<v){v=e;r=i;c=j;if(e===0)break outer;}}
   if(v===h){while(out.length<17)out.push(h);break;}
   out.push(v);[a[r],a[k]]=[a[k],a[r]];
   for(let i=k;i<17;i++)[a[i][k],a[i][c]]=[a[i][c],a[i][k]];
   let t=p**BigInt(v),unit=inv(a[k][k]/t,m/t);
   for(let i=k+1;i<17;i++){const ratio=(a[i][k]/t)*unit%(m/t);for(let j=k+1;j<17;j++)a[i][j]=mod(a[i][j]-ratio*a[k][j],m);}
  }
  return out;
 }
 let state=151211593,next=()=>state=(Math.imul(state,1664525)+1013904223)>>>0;
 function roots(p,h){let roots=[];for(let n=0n;n<p;n++)if(mod(n*n-n-4n,p)===0n)roots.push(n);
  for(let k=1;k<h;k++){const m=p**BigInt(k);roots=roots.map(r=>r+m*mod(-((r*r-r-4n)/m)*inv(mod(2n*r-1n,p),p),p));}
  return roots;
 }
 let checks=0;const table=[];const p=2n;
 for(const h of [1,2,3,4,5,6,8,10,12]){
  let count=0;const m=2n**BigInt(h),rr=roots(2n,h);assert.equal(rr.length,2);
  for(const root of rr){
   const odd=Number(root%2n);
   for(let exc=0;exc<=(odd?2:3);exc++)for(let it=0;it<48;it++){
    let order=V.slice();
    for(let j=16;j>0;j--){let k=next()%(j+1);[order[j],order[k]]=[order[k],order[j]];}
    let d=Array(17).fill(root);
    for(let k=0;k<17;k++){
     let e=k<exc?0:it%5===0?h:1+next()%h;
     let diff=BigInt(1+2*(next()%31))*2n**BigInt(e);
     if(k<exc&&it%3===0)diff=rr.find(x=>x!==root)-root;
     d[order[k]]=mod(root+diff,m);
    }
    let expected=d.map(x=>valuation(mod(x-root,m),p,h));
    if(!odd)expected.push(Math.min(2,h));expected.sort((a,b)=>a-b);
    let baseline=odd?9:8,levels=12-baseline;
    let values=smith(d,p,h);
    assert.deepEqual(values.slice(0,baseline),Array(baseline).fill(0));
    assert.deepEqual(values.slice(baseline,12),expected.slice(0,levels));
    const changed=d.filter(x=>x!==root).length, allowed=(!odd&&h<=2)?3:2;
    assert.equal(values.filter(e=>e<h).length<=11,changed<=allowed);
    count++;checks++;
   }
  }
  const n=m-1n, odd=1n+17n*n+136n*n*n;
  table.push({h,tested:count,admissibleDiagonalTuples:String(2n*odd+(h<=2?680n*n*n*n:0n))});
 }
 return {testedModularSmithForms:checks,table};
}
console.log(JSON.stringify(validateSmith(),null,2));
