"use strict";
const fact=k=>{let a=1;for(let j=2;j<=k;j++)a*=j;return a;};
function parts(k){
  const ans=[];function visit(p){
    if(p.length===k){const d=Array.from({length:1+Math.max(...p)},(_,i)=>p.filter(j=>j===i).length);if(!d.includes(1))ans.push([p,d]);return;}
    for(let j=0;j<=(p.length?1+Math.max(...p):0);j++)visit([...p,j]);
  }visit([]);return ans;
}
function perms(a){return a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(b=>[x,...b])):[[]];}
function table(k){
  const res={};
  function labels(M){return perms(M.map((_,i)=>i)).flatMap(a=>perms(M[0].map((_,j)=>j)).map(b=>a.map(i=>b.map(j=>M[i][j]).join("")).join("/")));}
  for(const [p,d] of parts(k))for(const [s,e] of parts(k)){
    const M=d.map(()=>e.map(()=>0));for(let i=0;i<k;i++)M[p[i]][s[i]]++;
    const key=[...labels(M),...labels(M[0].map((_,j)=>M.map(row=>row[j])))].sort()[0];
    res[key]=(res[key]||0)+[...d,...e].reduce((a,v)=>a*fact(v-1),(-1)**(k+d.length+e.length));
  }return res;
}
function value(key,B){
  const M=key.split("/").map(s=>Array.from(s,Number)),r=M.length,c=M[0].length,n=B.length;let sum=0n;
  function visit(p){if(p.length<r+c){for(let i=0;i<n;i++)visit([...p,i]);return;}
    let q=1n;for(let i=0;i<r;i++)for(let j=0;j<c;j++)q*=B[p[i]][p[r+j]]**BigInt(M[i][j]);sum+=q;
  }visit([]);return sum;
}
function permanent(B){
  const n=B.length,cache=new Map();function row(mask){if(!mask)return [1n];if(cache.has(mask))return cache.get(mask);
    let r=0;for(let v=mask;v;v&=v-1)r++;const i=n-r,ans=Array(r+1).fill(0n);
    for(let j=0;j<n;j++)if(mask&(1<<j)){const q=row(mask^(1<<j));for(let z=0;z<q.length;z++){ans[z]+=q[z];ans[z+1]-=B[i][j]*q[z];}}
    cache.set(mask,ans);return ans;
  }return row((1<<n)-1);
}
function verify(){const tables=[3,4,5].map(k=>({k,num:table(k),den:fact(k)})),controls=[];
  for(let n=5;n<=8;n++)for(let seed=1;seed<=3;seed++){const B=Array.from({length:n},()=>Array(n).fill(0n));
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){const z=BigInt(((i+1)**2*137+(j+3)**3*149+seed*(i+3)*(j+7)*383)%13-6);
      B[i][j]+=z;B[j][i]+=z;B[i][i]-=z;B[j][j]-=z;}
    const p=permanent(B);for(const {k,num,den} of tables){
      const s=Object.entries(num).reduce((a,[key,w])=>a+BigInt(w)*value(key,B),0n);
      if(s*BigInt(fact(n-k))!==p[k]*BigInt(den))throw Error("coefficient "+[n,seed,k]);
    }controls.push({n,seed,fifth:p[5].toString()});
  }return {tables,controls};
}
module.exports={verify};if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
