'use strict';
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function choose(n,k){if(k<0||k>n)return 0n;let t=1n;for(let i=1;i<=k;i++)t=t*BigInt(n+1-i)/BigInt(i);return t;}
function primitiveWeights(h){
  const c=Array(h+1).fill(0n);
  for(let s=1;s<2**h;s++){let d=0,k=0;for(let j=1;j<=h;j++)if((s>>j-1)&1){d=gcd(d,j);k++;}if(d===1)c[k]++;}
  return c;
}
function predicted(h,m){return primitiveWeights(h).reduce((a,v,j)=>a+v*choose(m,j)*choose(m+j-1,j-1),0n);}
function countVectors(h,m){
  // Count the coefficient vectors directly. Negative and positive budgets
  // each decrease independently; the sign of the total fixes orientation.
  let result=0n;
  function go(i,p,q,g){
    if(i===m){if(p>q&&g===1)result++;return;}
    for(let v=-(h-1-q);v<=h-p;v++)go(i+1,p+Math.max(v,0),q+Math.max(-v,0),gcd(g,Math.abs(v)));
  }
  go(0,0,0,0);return result;
}
function tests(){
  const cases=[];for(let h=1;h<=6;h++)for(let m=1;m<=7;m++){
    const counted=countVectors(h,m),formula=predicted(h,m);
    if(counted!==formula)throw Error('incorrect all-order count '+[h,m,counted,formula]);
    if(h===3&&12n*formula!==BigInt(m)**5n+13n*BigInt(m)**3n-2n*BigInt(m))throw Error('incorrect ternary simplification');
    cases.push({h,m,forbidden:String(formula)});
  }
  return {method:'primitive coefficient vectors with bounded positive and negative masses versus gcd-subset sum',cases};
}
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(tests(),null,2));
if(typeof module!=='undefined')module.exports={countVectors,predicted,tests};
