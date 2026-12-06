function originalWalk(n){const m=x=>(x%n+n)%n,rad=n*n*n*n;const enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d,src=enc(1,0,0,1),dist=new Int16Array(rad).fill(-1),Q=[src];dist[src]=0;for(let head=0;head<Q.length;head++){const id=Q[head];let j=id,d=j%n;j=(j-d)/n;let c=j%n;j=(j-c)/n;let b=j%n,a=(j-b)/n;for(const y of [enc(a,m(b+a),c,m(d+c)),enc(a,m(b-a),c,m(d-c)),enc(b,m(-a),d,m(-c)),enc(m(-b),a,m(-d),c)])if(dist[y]===-1){dist[y]=dist[id]+1;Q.push(y);}}

  const hist=[];for(const k of Q)hist[dist[k]]=(hist[dist[k]]||0)+1;if(hist.at(-1)>hist.at(-2))throw Error('terminal rise '+n);return [n,hist.at(-2),hist.at(-1)];}


const rows=[];for(let n=5;n<59;n+=2)rows.push(originalWalk(n));console.log(JSON.stringify(rows));
