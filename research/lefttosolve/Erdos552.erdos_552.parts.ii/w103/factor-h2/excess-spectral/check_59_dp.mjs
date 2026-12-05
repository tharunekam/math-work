function independent(){const k=8,n=59,byLeast={},rowsTried={},surv=[];let total=0;
function parts(rest,max,cur){if(rest===0){check(cur);return}for(let a=Math.min(rest,max);a>=3;a--)if(rest===a||rest-a>=3)parts(rest-a,a,[...cur,a]);}
function row(ls,i){const a=ls[i], target=a+5, mask=(1n<<BigInt(target+1))-1n;
let dp=Array(9).fill(0n);dp[0]=1n;
for(let j=0;j<ls.length;j++){
 const b=ls[j],next=Array(9).fill(0n);
 for(let x=0;x<=8;x++){
   if(x>b-(i===j?1:0))continue;
   if(a*x%b)continue;const y=a*x/b;
   if(x>1 && b%a!==0)continue;
   if(y>1 && a%b!==0)continue;
   if(i===j && a%2===1 && (x%2===1 || x>2))continue;
   const moment=BigInt(x*y);for(let d=x;d<=8;d++)next[d]|=(dp[d-x]<<moment)&mask;
 }
 dp=next;
}return ((dp[8]>>BigInt(target))&1n)!==0n;}
function check(ls){total++;const min=ls[ls.length-1];byLeast[min]=(byLeast[min]||0)+1;let last=0;
 for(let i=0;i<ls.length;i++){if(i&&ls[i]===ls[i-1])continue;last++;if(!row(ls,i)){rowsTried[last]=(rowsTried[last]||0)+1;return}}surv.push(ls);}
parts(n,n,[]);return{total,byLeast,rowsTried,surv};}
console.log(JSON.stringify(independent(), null, 2));
