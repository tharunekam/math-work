function formalCounts(results){
const bc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
return results.map(({r,groups,L,mode,n,K})=>{const m=(1<<r)-1,g=groups.length,b=g*L,A=[],B=[],map=j=>mode==="basis"?1<<((j-1)%r):j;
for(let t=0;t<(1<<b);t++){let ev=true,od=true;for(let h=0;h<g;h++){let z=bc((t>>(h*L))&((1<<L)-1))%2;ev&&=z===0;od&&=z===1}if(mode==="global"){let allow=true;for(let h=1;h<g;h++)allow&&=((t>>(h*L))&1)===0;ev=allow&&bc(t)%2===0;od=allow&&bc(t)%2===1}if(ev)A.push(t);if(od)B.push(t)}
let formal=0;const cache=new Map();for(let t of A)for(let u of B){let U=0;for(let i=0;i<b;i++)if(((t^u)>>i)&1){let [x,y]=groups[Math.floor(i/L)];U|=(1<<x)|(1<<y)}if(!cache.has(U)){let sum=0;for(let d=0;d<=m;d++){let H=U;for(let j=1;j<=m;j++)if(bc(d&map(j))%2)H|=1<<j;let words=new Set();for(let x=0;x<=m;x++){let word=0;for(let j=1;j<=m;j++)if((H&(1<<j))&&bc(x&map(j))%2)word|=1<<j;words.add(Math.min(word,H^word))}sum+=words.size}cache.set(U,sum)}formal+=cache.get(U)}
if(K>formal)throw Error("actual exceeds formal bound");return {r,groups,L,mode,n,actual:K,formal,exceptionalReduction:formal-K,typePairs:A.length*B.length}
})}
const fs=require('fs'); console.log(JSON.stringify(formalCounts(JSON.parse(fs.readFileSync(__dirname+'/results.json','utf8'))),null,2));
