function trialAudit(){
 const targets=[50014262756725,50014262874655,50014263223223,50014263337687,50014263639859],limit=50014263779328;
 let f=[0,1];while(f.at(-1)<=limit-3)f.push(f.at(-1)+f.at(-2));f.pop();
 const c=[1n];for(let t=1;;t++){let z=1n;for(let j=1;j<=t;j++)z=z*BigInt(t+j)/BigInt(j);z/=BigInt(t+1);if(z>BigInt(limit-3))break;c.push(z)}
 let root=Math.floor(Math.sqrt(limit)),sieve=new Uint8Array(root+1);sieve.fill(1,2);let ps=[];for(let q=2;q<=root;q++)if(sieve[q]){ps.push(q);if(q*q<=root)for(let j=q*q;j<=root;j+=q)sieve[j]=0}
 let rows=[],results=[],pairs=0,divisions=0;
 function trial(v){if(v<3||v%2===0)return false;for(let q of ps){if(q*q>v)break;divisions++;if(v%q===0)return false}return true}
 for(let n of targets){let count=0,distinct=new Set();for(let i=2;i<f.length;i++)for(let j=1;j<c.length;j++){let p=n-f[i]-Number(c[j]);if(p<3)continue;pairs++;if(trial(p)){count++;distinct.add(p);rows.push([n,i,j,p].join("\t"))}}results.push([n,count,distinct.size])}
 if(pairs!==8575||divisions!==42979623||ps.length!==481237||JSON.stringify(results)!==JSON.stringify([[50014262756725,14,14],[50014262874655,11,11],[50014263223223,14,14],[50014263337687,14,14],[50014263639859,13,13]]))throw Error("audit failure");
 return {rows:rows.join("\n")+"\n",results,pairs,divisions,primes:ps.length};
}
console.log(trialAudit().rows.trimEnd());
