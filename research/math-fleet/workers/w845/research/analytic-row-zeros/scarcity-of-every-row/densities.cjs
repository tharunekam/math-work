'use strict'
const L=10080,s=Array(L).fill(0);s[0]=1
for(let k=1;k<=9;k++)for(let n=k;n<L;n++)s[n]^=s[n-k]
const D=[1];for(let k=1;k<=9;k++){const l=D.length;D.length+=k;D.fill(0,l);for(let j=l-1;j>=0;j--)D[j+k]^=D[j]}
for(let n=0;n<L+D.length;n++){let b=0;for(let j=0;j<D.length;j++)if(n-j>=0&&n-j<L)b^=D[j]*s[n-j];if(b!==Number(n===0||n===L))throw Error('period')}
const out=[]
for(let k=1;k<=9;k++){if(L%k)throw Error('period divisibility');let counts=Array(k).fill(0)
 for(let n=0;n<L;n++)counts[n%k]+=s[n];const best=Math.min(...counts),r=counts.indexOf(best);let f=0;while(!s[k*f+r])f++
 if(56*best>27*(L/k))throw Error('density')
 out.push({weight:k,component_counts:counts,component_period:L/k,chosen_residue:r,first_nonzero_index:f,minimum_numerator:best})
}
console.log(JSON.stringify(out,null,2))
