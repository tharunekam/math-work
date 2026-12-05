function run(N) {
  const ranks=[0,0,2,0,8,8,0,10,0,14,0,4,0,0,6,8,0,4,2,10,0,0,0,0,0,10,0,4,6,4,4,0,0,0,0,0,8,8,0,6,0,14,0,4,14,4,0,0,0,4,2,6,0,0,0,0,0,6,0,4,10,4,4,0];
  const potential=[6,3,3,0,2,0,1,0];
  const ether=new Set([103,115,57,28,78]);
  const origin=N+8;
  let row=new Uint8Array(2*N+20); row[origin]=1;
  function step(a){let b=new Uint8Array(a.length);for(let i=1;i+1<a.length;i++)b[i]=a[i-1]^(a[i]|a[i+1]);return b;}
  const word=(r,i,n)=>{let v=0;for(let j=0;j<n;j++)v|=r[i+j]<<j;return v;};
  const P=(r,i)=>potential[word(r,i+1,3)];
  const slack=(r,s,i)=>P(s,i)-P(r,i)+4*(4-r[i]-r[i+1]-r[i+2]-r[i+3])-(1-r[i])-6;
  const insist=(x,msg)=>{if(!x)throw Error(msg);};
  let M=0,B=0,Q=0,records=[];
  let nx=step(row);
  for(let t=0;t<N;t++){
    const nx2=step(nx);
    let m=0,b=0,q=0,qn=0,pt=0,pn=0;
    for(let j=origin-t;j<=origin+t;j++){
      const u=word(row,j-1,7),v=Number(!ether.has(u)),d=slack(row,nx,j),e=slack(nx,nx2,j);
      insist(d>=0&&d<=9&&4*v+ranks[u&63]<=5*(d+e)+ranks[u>>1],'local charge');
      m+=1-row[j];b+=v;q+=d;pt+=P(row,j);
    }
    for(let j=origin-t-1;j<=origin+t+1;j++){qn+=slack(nx,nx2,j);pn+=P(nx,j);}
    insist(q<=pn-pt+15*m-6*(2*t+1)+24&&4*b<=5*(q+qn)+14,'row charges');
    M+=m;B+=b;Q+=q;
    const n=t+1;
    insist(Q<=15*M-6*n*n+36*n+6&&4*B<=30*(5*M-2*n*n)+464*n+105,'triangle charges');
    if((n&(n-1))===0)records.push({N:n,M,B,Q,excess:5*M-2*n*n,excessOverN:(5*M-2*n*n)/n});
    row=nx; nx=nx2;
  }
  return records;
}

console.log(JSON.stringify(run(Number(process.argv[2] || 1024)),null,2));
