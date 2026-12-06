function analyzeEquality(rows,terms,mask,limit=4000,strictMask=mask){
 const V=rows[0].map((_,i)=>i).filter(i=>mask>>i&1),vec=rows.map(z=>V.map(i=>BigInt(z[i])));
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const primitive=v=>{const g=v.reduce(gcd,0n);return g>1n?v.map(x=>x/g):v;};
 let calls=0;
 const pairs=terms.filter(z=>Number.isInteger(z[0])&&Number.isInteger(z[1])&&BigInt(String(z[2]).split('/')[0])>0n).map(z=>z.slice(0,2));
 const sq=terms.filter(z=>z[0]==='square'&&BigInt(String(z[2]).split('/')[0])>0n);
 let eq=new Set;for(const [i,j] of pairs)if(i===j)eq.add(i);for(const z of sq){eq.add(vec.length);vec.push(V.map(i=>BigInt(z[1][i])));}
 function dfs(zero){
  if(++calls>limit)return {open:'budget'};
  const basis=[];
  function reduce(v){let r=v;for(const [p,b] of basis){let k=r[p];if(k!==0n)r=primitive(r.map((q,i)=>q*b[p]-k*b[i]));}return primitive(r);}
  for(const i of zero){let r=reduce(vec[i]);const p=r.findIndex(q=>q!==0n);if(p<0)continue;if(r[p]<0n)r=r.map(q=>-q);
   // Insert pivot before later pivots; earlier basis rows need not be reduced at later columns.
   basis.push([p,r]);basis.sort((a,b)=>a[0]-b[0]);}
  const status=vec.map(v=>{let r=reduce(v);if(r.every(q=>q===0n))return 0;if(r.every(q=>q>=0n)&&r.some((q,k)=>q>0n&&((strictMask>>V[k])&1)))return 1;if(r.every(q=>q<=0n)&&r.some((q,k)=>q<0n&&((strictMask>>V[k])&1)))return -1;return 2;});
  // Every original cone row is nonnegative; every coordinate belonging to T is positive.
  if(status.slice(0,rows.length).includes(-1))return {why:'negative'};
  if(V.some(i=>((strictMask>>i)&1)&&(status[i]===0||status[i]===-1)))return {why:'coordinate'};
  const next=new Set(zero);let amb=null;
  for(const [i,j] of pairs){if(status[i]===0||status[j]===0)continue;
    if(status[i]===1&&status[j]===1)return {why:'positive_product'};
    if(status[i]===1)next.add(j);else if(status[j]===1)next.add(i);else if(!amb)amb=[i,j];}
  if(next.size>zero.size)return dfs(next);
  if(!amb)return {open:'candidate',rank:basis.length,free:V.length-basis.length};
  const a=dfs(new Set([...zero,amb[0]]));if(a.open)return a;
  const b=dfs(new Set([...zero,amb[1]]));if(b.open)return b;return {why:'branch'};
 }
 return {...dfs(eq),calls};
}
