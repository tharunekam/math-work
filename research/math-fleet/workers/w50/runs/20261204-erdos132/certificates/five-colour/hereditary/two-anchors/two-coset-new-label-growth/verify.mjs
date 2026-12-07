export function check(last=35) {
  const modulus=new Map();
  function phi(n) {
    if(modulus.has(n))return modulus.get(n);
    let a=Array(n+1).fill(0n);a[0]=-1n;a[n]=1n;
    for(let j=1;j<n;j++)if(n%j===0){
      const b=phi(j),q=Array(a.length-b.length+1).fill(0n);
      for(let i=q.length-1;i>=0;i--){q[i]=a[i+b.length-1];for(let k=0;k<b.length;k++)a[i+k]-=q[i]*b[k];}
      if(a.some(x=>x!==0n))throw Error("cyclotomic quotient failed");
      a=q;
    }
    modulus.set(n,a);return a;
  }
  const reports=[];
  for(let m=3;m<=last;m++){
    const N=4*m,M=phi(N),dim=M.length-1;
    function reduce(v){const a=Array(Math.max(v.length,dim)).fill(0n);v.forEach((x,j)=>a[j]=BigInt(x));
      for(let j=a.length-1;j>=dim;j--)for(let i=0;i<dim;i++)a[j-dim+i]-=a[j]*M[i];
      return a.slice(0,dim);
    }
    const powers=[reduce([1n])];for(let j=1;j<N;j++)powers.push(reduce([0n,...powers[j-1]]));
    const root=j=>powers[(j%N+N)%N], add=(a,b)=>a.map((x,j)=>x+b[j]), sub=(a,b)=>a.map((x,j)=>x-b[j]), times=(n,a)=>a.map(x=>BigInt(n)*x);
    const mul=(a,b)=>{const r=Array(2*dim-1).fill(0n);for(let i=0;i<dim;i++)if(a[i])for(let j=0;j<dim;j++)if(b[j])r[i+j]+=a[i]*b[j];return reduce(r);};
    const key=a=>a.join(","),one=root(0),zero=reduce([]),old=new Set(),both=(a,b)=>new Set([...a,...b]);
    function squared(v,cv,j){return key(add(mul(v,cv),sub(one,add(mul(cv,root(j)),mul(v,root(-j))))));}
    for(let i=0;i<m;i++){if(i)old.add(squared(one,one,4*i));old.add(squared(one,one,4*i+1));}
    for(const [name,p,cp] of [["between",times(2,add(one,root(1))),times(2,add(one,root(-1)))],["first",times(2,one),times(2,one)],["second",times(2,root(1)),times(2,root(-1))],["generic",add(times(2,one),root(1)),add(times(2,one),root(-1))]]){
      if(key(p)===key(zero)||key(mul(p,cp))===key(one))throw Error("forbidden observer");
      const a=new Set,b=new Set;
      for(let j=0;j<m;j++){a.add(squared(p,cp,4*j));b.add(squared(p,cp,4*j+1));}
      const union=both(a,b),fresh=[...union].filter(x=>!old.has(x)).length;
      const expected=name==="between"?[m,m,m]:name==="first"?[(m>>1)+1,m,m+(m>>1)+1]:name==="second"?[m,(m>>1)+1,m+(m>>1)+1]:[m,m,2*m];
      if([a.size,b.size,union.size].join()!=expected.join())throw Error("wrong geometric split "+[m,name,a.size,b.size,union.size]);
      reports.push({m,name,first:a.size,second:b.size,union:union.size,old:old.size,new:fresh});
    }
  }
  return reports;
}

import fs from "node:fs";import {createHash} from "node:crypto";const rows=check(35),r=JSON.parse(fs.readFileSync(new URL("./reflection.json",import.meta.url),"utf8"));if(JSON.stringify(rows)!==JSON.stringify(r.rows))throw Error("exact spectra changed");console.log("132 physical spectra accepted through order 35",createHash("sha256").update(JSON.stringify(rows)).digest("hex"));
