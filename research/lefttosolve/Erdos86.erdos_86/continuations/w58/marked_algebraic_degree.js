'use strict';
const assert=require('node:assert/strict');
function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
function marked(n){
  const N=1<<n,I=Array.from({length:n},(_,i)=>i),V=Array.from({length:N},(_,i)=>i);
  const edges=I.map(()=>Array(N));let e=0;
  for(const i of I)for(const x of V)if(!(x>>i&1))edges[i][x]=edges[i][x^(1<<i)]=e++;
  const faces=[];
  for(const i of I)for(const j of I.slice(i+1))for(const x of V)if(!(x&((1<<i)|(1<<j))))
    faces.push([i,j,x,[edges[i][x],edges[j][x],edges[i][x^(1<<j)],edges[j][x^(1<<i)]]]);
  let graphs=0,marks=0,extremeChecks=0,transferChecks=0,priceChecks=0;
  const weights=I.map(i=>i+1),mass=weights.reduce((a,b)=>a+b,0);
  for(let h=0;h<1<<e;h++){
    if(faces.some(([i,j,x,ids])=>ids.every(k=>h>>k&1)))continue;
    graphs++;
    const f=edges.map(row=>row.map(k=>(h>>k)&1));
    const g=f.map((row,i)=>{
      let best=null,err=N+1;
      for(const v of V)if(!(v>>i&1))for(const c of [0,1]){
        const test=V.map(x=>c^(pop(x&v)&1)),m=test.reduce((s,a,x)=>s+(a!==row[x]),0);
        if(m<err){best=test;err=m;}
      }
      return best;
    });
    const signed=V.map(x=>I.reduce((s,i)=>s+weights[i]*(2*f[i][x]-1),0));
    const rowError=I.map(i=>V.reduce((a,x)=>a+(f[i][x]!==g[i][x]),0));
    let pairs=0;
    for(const [i,j,x,ids] of faces){
      const [a,b,c,d]=ids.map(k=>h>>k&1);
      const term=(a+b+c+d===0?1:(a===c&&b===d&&a!==b?-1:0));
      pairs+=8*weights[i]*weights[j]*term;
    }
    const diag=N*weights.reduce((a,b)=>a+b*b,0);
    assert.equal(signed.reduce((a,b)=>a+b*b,0),diag+pairs);
    assert.ok(signed.reduce((a,x)=>a+x*x+mass*x,0)<=2*mass*signed.reduce((a,x)=>a+Math.max(0,x),0));
    priceChecks+=2;
    let maxSignal=-Infinity;
    for(let w=0;w<1<<N;w++){
      marks++;const twice=I.map(i=>V.reduce((a,x)=>a+((w>>x)&1)*(2*f[i][x]-1),0));
      const score=twice.reduce((a,v,i)=>a+weights[i]*v,0);
      maxSignal=Math.max(maxSignal,score);
      if(n===2||w%31===0){
        for(const j of I)for(const i of I)if(i!==j){
          const sides=[0,1].map(b=>V.filter(x=>(x>>j&1)===b));
          const pen=8;
          const local=sides.map(cell=>cell.reduce((a,x)=>a+((w>>x)&1)*(2*f[i][x]-1)-2*pen*(f[i][x]!==g[i][x]),0));
          assert.equal(local[0]+local[1],twice[i]-2*pen*rowError[i]);transferChecks++;
        }
      }
    }
    assert.equal(maxSignal,signed.reduce((a,x)=>a+Math.max(0,x),0));extremeChecks++;
  }
  return {n,graphs,marks,extremeChecks,transferChecks,priceChecks};
}
function degreeDrop(n,k){
  const active=Array.from({length:n-2},(_,j)=>j+1),m=active.length,axes=(1<<n)-1;
  const mask=active.reduce((a,i)=>a|1<<i,0);
  const value=(f,x)=>f.reduce((s,t)=>s^+((x&t)===t),0);
  let checks=0;
  for(const i of active){
    const monom=[];
    for(let t=0;t<=axes;t++)if(!(t>>i&1)&&pop(t)<=k){
      if(pop(t)===k&&(t&~mask)===0){
        if((pop(t&((1<<i)-1))+3*k)%3!==1)monom.push(t);
      }else if((t*37+i*23+k)%7<3)monom.push(t);
    }
    for(const z of [0,1,1<<(n-1),1|(1<<(n-1))]){
      const lifted=Array.from({length:1<<m},(_,x)=>x<<1|z);
      const top=monom.filter(t=>pop(t)===k&&(t&~mask)===0);
      const profile=new Map(),truth=[];
      for(const x of lifted){
        const key=pop((x&mask)&((1<<i)-1))+','+pop((x&mask)&~((1<<(i+1))-1));
        const b=value(top,x);
        if(profile.has(key))assert.equal(profile.get(key),b);else profile.set(key,b);
        truth.push(value(monom,x)^b);checks++;
      }
      const coef=truth.slice();
      for(let j=0;j<m;j++)for(let x=0;x<1<<m;x++)if(x>>j&1)coef[x]^=coef[x^(1<<j)];
      for(let x=0;x<1<<m;x++){if(coef[x])assert.ok(pop(x)<k);checks++;}
    }
  }
  return {n,k,checks};
}
process.stdout.write(JSON.stringify({census:[2,3].map(marked),degreeDrop:[1,2,3,4].map(k=>degreeDrop(8,k))},null,2)+'\n');
