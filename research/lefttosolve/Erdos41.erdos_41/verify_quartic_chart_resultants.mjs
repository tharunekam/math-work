function restrictedQuartic(maxN=64){
  const abs=x=>x<0n?-x:x;
  const gcd=(x,y)=>y===0n?abs(x):gcd(y,x%y);
  const determinant=(a)=>{
    const n=a.length;if(!n)return 1n;
    let old=1n,sgn=1n;for(let k=0;k<n-1;k++){
      let pivot=k;while(pivot<n&&a[pivot][k]===0n)pivot++;
      if(pivot===n)return 0n;
      if(pivot!==k){[a[pivot],a[k]]=[a[k],a[pivot]];sgn=-sgn;}
      for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){
        const val=a[i][j]*a[k][k]-a[i][k]*a[k][j];if(val%old!==0n)throw Error("nonexact Bareiss division");a[i][j]=val/old;
      }
      old=a[k][k];
    }
    return sgn*a[n-1][n-1];
  };
  const resultant=(f,g)=>{
    const n=f.length-1,m=g.length-1;
    if(n<0||m<0){
      const h=n<0?g:f;
      return h.length===1?abs(h[0]):0n;
    }
    if(n===0&&m===0)return gcd(f[0],g[0]);
    const L=n+m,mat=Array.from({length:L},()=>Array(L).fill(0n));
    for(let i=0;i<m;i++)for(let j=0;j<=n;j++)mat[i][i+j]=f[n-j];
    for(let i=0;i<n;i++)for(let j=0;j<=m;j++)mat[i+m][i+j]=g[m-j];
    return abs(determinant(mat));
  };
  const val=Array.from({length:maxN+1},()=>Array.from({length:4},()=>new Map()));
  for(let j=0;j<4;j++)val[j][j].set(0,1n);
  for(let n=4;n<=maxN;n++)for(let h=0;h<4;h++){
    for(const [i,c] of val[n-3][h])val[n][h].set(i+1,c);
    for(const [i,c] of val[n-4][h])val[n][h].set(i,c+(val[n][h].get(i)??0n));
  }
  const normal=(n,h)=>{
    const x=val[n][h];if(!x.size)return [];
    const lo=Math.min(...x.keys()),hi=Math.max(...x.keys()),out=[];
    for(let i=lo;i<=hi;i+=4){if((n-h-3*i)%4!==0 || n-h-3*i<0)throw Error("weight");out.push(x.get(i)??0n);}
    return out;
  };
  const isB3=(ls)=>{const set=new Set();for(let i=0;i<ls.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){const x=ls[i]+ls[j]+ls[k];if(set.has(x))return false;set.add(x);}return true;};
  const polys=Array.from({length:maxN+1},(_,n)=>[normal(n,2),normal(n,3)]);
  const rs=[];for(let r=5;r<=maxN;r++){
    if(!isB3([0,1,4,r]))continue;
    const [f,g]=polys[r],res=resultant(f,g);
    rs.push({r,p2:f.map(String),p3:g.map(String),necessary_prime_divisor:res.toString()});
  }
  return {maxN,rows:rs};
}
const r=restrictedQuartic();
const value=n=>BigInt(r.rows.find(e=>e.r===n).necessary_prime_divisor);
const gcd=(a,b)=>b?gcd(b,a%b):a;
if(r.rows.length!==52||r.rows.some(e=>e.necessary_prime_divisor==='0')||gcd(value(26),value(38))!==1n||gcd(value(27),value(38))!==1n)throw Error('unexpected chart elimination');
console.log(JSON.stringify(r,null,2));
