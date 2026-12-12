function replay(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const choose=(n,k)=>{let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a};
  const fact=n=>{let a=1n;for(let j=2;j<=n;j++)a*=BigInt(j);return a};
  const frac=(a,b)=>{let g=gcd(a,b);return [String(a/g),String(b/g)]};
  function vectors(p,s){const v=[];for(let i=1;i<p**(s+1);i++){let x=i,a=[];for(let j=0;j<=s;j++){a.push(x%p);x=Math.floor(x/p)}if(a.find(x=>x!==0)===1)v.push(a)}return v}
  let checks=0,degreeChecks=0,rows=[];
  for(const [p,s] of [[2,2],[3,2],[5,2],[2,3],[3,3],[2,4]]){
    const v=vectors(p,s),t=v.length,h=(p**s-1)/(p-1);assert(t===(p**(s+1)-1)/(p-1),"point count");
    const masks=v.map(x=>v.reduce((m,y,j)=>x.reduce((a,z,i)=>a+z*y[i],0)%p===0?m|(1n<<BigInt(j)):m,0n));
    const pop=m=>{let n=0;for(;m;m&=m-1n)n++;return n};
    for(let j=0;j<t;j++){assert(pop(masks[j])===h,"row degree");assert(masks.filter(m=>(m>>BigInt(j))&1n).length===h,"column degree");degreeChecks+=2}
    const full=(1n<<BigInt(t))-1n;
    function dfs(start,depth,mask){if(depth===s){checks++;assert(mask!==0n,"omitted labels uncovered");return}for(let i=start;i<=t-(s-depth);i++)dfs(i+1,depth+1,mask&masks[i]);}
    dfs(0,0,full);
    let L=1;const chain=[L];for(let i=0;i<s;i++){L=Math.floor((t*L+h-1)/h);chain.push(L)}assert(L===t,"sharp recursion");
    for(const a of [1,2,3,4]){
      const q=t*a,r=p**s*a,k=q-s;assert(k>r,"admissible");
      const value=frac(fact(r)*(choose(q,r)-BigInt(t)),BigInt(q)**BigInt(r));rows.push({p,s,a,q,k,r,t,h,chain,value});
    }
  }
  return {checks,degreeChecks,rows};
}
console.log(JSON.stringify(replay(),null,2));
