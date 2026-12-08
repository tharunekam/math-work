function fractions(maxLength){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const add=(a,b)=>{const x=a[0]*b[1]+b[0]*a[1],y=a[1]*b[1],g=gcd(x,y);return [x/g,y/g]};
  let sum=[0n,1n];const rows=[];
  for(let h=1;h<maxLength;h++){
    let x=0,y=1%h;const a=Array(h).fill(0),b=Array(h).fill(0);let T=0;
    do{a[x]++;b[(x*x)%h]++;[x,y]=[y,(x+y)%h];T++;}while(x!==0||y!==1%h);
    const n=4n*a.reduce((s,c)=>s+BigInt(c)**2n,0n)+b.reduce((s,c)=>s+BigInt(c)**2n,0n),d=8n*BigInt(T)**2n;
    sum=add(sum,[n,d]);rows.push({length:h+1,period:T,ordinary:a,squares:b,constant:sum.map(String)});
  }return rows;
}
function denseSteps(Ys,lens) {
  const T=Math.max(...Ys)*(Math.max(...lens)-1),bound=BigInt(T),f=[0n,1n];while(f.at(-1)<=3n*bound)f.push(f.at(-1)+f.at(-2));
  const gaps=new Set;for(const square of [false,true])for(let i=square?2:0;i<f.length;i++)for(let j=i+1;j<f.length;j++){
    const g=square?f[j]**2n-f[i]**2n:f[j]-f[i];if(g>bound)break;if(g>0n)gaps.add(Number(g));
  }
  return Ys.map(Y=>{const vals=new Set,res=[];for(let h=1;h<Math.max(...lens);h++){for(const g of gaps)if(g%h===0&&g<=h*Y)vals.add(g/h);if(lens.includes(h+1))res.push({length:h+1,dense:vals.size})}
    return {Y,results:res}});
}
function finitePatterns(d,k) {
  const bound=(k-1)*d;let f=[0,1];while(f.at(-1)<=bound*3)f.push(f.at(-1)+f.at(-2));
  const K=Math.max(6,3+f.findIndex(x=>x>bound));while(f.length<=2*K)f.push(f.at(-1)+f.at(-2));
  for(let h=1;h<k;h++)for(const sq of [false,true])for(let i=sq?2:0;i<f.length;i++)for(let j=i+1;j<f.length;j++){
    if((sq?f[j]**2-f[i]**2:f[j]-f[i])===d*h)return {d,k,case:"uniformly positive lower density",multiplicity:h,axis:sq?"squared":"ordinary",pair:[i,j]};
  }
  const shifts=new Set;for(let i=2;i<=2*K;i++)for(let j=2;j<=K;j++)if(i%3||j%3)shifts.add(f[i]+f[j]**2);
  const pairs=new Map;for(const s of shifts)for(let i=0;i<k;i++){
    const c=s-i*d;if(!pairs.has(c))pairs.set(c,[]);pairs.get(c).push(i)
  }
  const menu=[...pairs].filter(([,x])=>x.length>=2).map(([c,J])=>({c,positions:J.sort((a,b)=>a-b)})).sort((a,b)=>a.c-b.c);
  return {d,k,case:menu.length?"prime order":"universally disjoint",M:menu.length,menu};
}

module.exports={fractions,denseSteps,finitePatterns};
