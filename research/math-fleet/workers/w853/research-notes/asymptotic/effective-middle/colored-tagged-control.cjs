'use strict';
function assertEqual(x,y,tag){if(x!==y)throw Error(tag+': '+x+' != '+y);}
function fact(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a;}
function colControl(X,Y,Z){
  const n=X.length, base=n+1, enc=(a,b,c)=>(a*base+b)*base+c;
  const polys=Array.from({length:n+1},()=>new Map());
  polys[0].set(0,1n);
  function add(p,k,v){p.set(k,(p.get(k)||0n)+v);}
  for(let i=0;i<n;i++)for(let k=i+1;k>0;k--)for(const [e,v] of polys[k-1]){
    add(polys[k],e+base*base,v*X[i]);add(polys[k],e+base,v*Y[i]);add(polys[k],e+1,v*Z[i]);
  }
  const C=Array.from({length:n+1},()=>Array(n+1).fill(0n));
  for(let k=0;k<=n;k++)for(const [e,v] of polys[k]){
    const a=Math.floor(e/base/base),b=Math.floor(e/base)%base,c=e%base;
    C[k][b+c]+=(c+k)%2?-fact(n-k)*fact(a)*fact(b)*fact(c)*v*v:fact(n-k)*fact(a)*fact(b)*fact(c)*v*v;
  }
  let tests=0;
  for(let t=0;t<=n;t++)for(let z=0;z<=n;z++){
    const T=BigInt(t),S=BigInt(z);
    const m=X.map((xi,i)=>X.map((xj,j)=>1n-T*(xi*xj+S*(Y[i]*Y[j]-Z[i]*Z[j]))));
    const sz=1<<n,dp=Array(sz).fill(0n);dp[0]=1n;
    for(let mask=0;mask<sz-1;mask++){let count=0;for(let j=0;j<n;j++)count+=(mask>>j)&1;
      for(let j=0;j<n;j++)if(!(mask&(1<<j)))dp[mask|(1<<j)]+=dp[mask]*m[count][j];}
    let pred=0n;for(let k=0;k<=n;k++)for(let j=0;j<=k;j++)pred+=C[k][j]*T**BigInt(k)*S**BigInt(j);
    assertEqual(dp[sz-1],pred,'colored n='+n+' t='+t+' z='+z);tests++;
  }
  return tests;
}
function mul(A,B){let out=Array(A.length+B.length-1).fill(0n);
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)out[i+j]+=A[i]*B[j];return out;}
function gram(A){return A.map(a=>A.map(b=>a[0]*b[0]+a[1]*b[1]));}
function mm(A,B){return A.map(r=>Array.from({length:B[0].length},(_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));}
function tr(A){return A.reduce((s,r,i)=>s+r[i],0n);}
function tagControl(loadings){
  const n=loadings.length,b=gram(loadings),pow=[null,b];for(let d=2;d<=5;d++)pow[d]=mm(pow[d-1],b);
  const tr2=tr(pow[2]),tr4=tr(pow[4]);
  const eightD=[8n,4n*tr2,tr2*tr2+2n*tr4];
  const doubleW=[0n,0n,0n];for(const u of loadings)mul(u,u).forEach((v,j)=>{doubleW[j]+=v;});
  let tests=0;
  for(let t=0;t<=4;t++){
    const tags=[];function tuples(start,left,seq){if(!left){tags.push(seq);return;}
      for(let i=start;i<n;i++)tuples(i,left-1,[...seq,i]);}
    tuples(0,t,[]);
    for(const ix of tags){
      const endpoints=Array.from({length:2*t},(_,j)=>({i:ix[j%t],c:Math.floor(j/t)}));
      function rec(nodes){
        const out=[0n,0n,0n,0n,0n];if(!nodes.length){out[0]=1n;return out;}
        const first=nodes[0];for(let j=1;j<nodes.length;j++){
          const second=nodes[j],rest=rec(nodes.filter((_,k)=>k&&k!==j)),offset=first.c===second.c?1:0;
          for(let d=offset;d<=4;d+=2)for(let z=0;z+d<=4;z++)out[z+d]+=pow[d+1][first.i][second.i]*rest[z];
        }return out;
      }
      const pair=rec(endpoints);let hol=[1n];for(const i of ix)hol=mul(hol,loadings[i]);
      for(let m=0;m<=2;m++){
        const degree=hol.length-1;
        const norm=hol.reduce((s,v,j)=>s+v*v*fact(j)*fact(degree-j),0n);
        let pred8=0n;for(let j=0;j<=m;j++)pred8+=eightD[j]*pair[2*(m-j)];
        assertEqual(8n*norm,4n**BigInt(m)*fact(m)**2n*pred8,'tag '+ix+' m='+m);
        hol=mul(hol,doubleW);tests++;
      }
    }
  }return tests;
}
function main(){
  let color=0,tags=0;
  for(let n=4;n<=7;n++)for(let seed=1;seed<=3;seed++){
    const mk=j=>{const a=Array.from({length:n-1},(_,i)=>BigInt(((i+1)*(i+j+2)*seed+3*j*i+seed*j)%7-3));a.push(-a.reduce((s,v)=>s+v,0n));return a;};
    color+=colControl(mk(1),mk(2),mk(3));
  }
  for(const v of [[[-1,1],[2,0],[-1,-1]],[[2,1],[-2,1],[1,0],[-1,-2]]])tags+=tagControl(v.map(r=>r.map(BigInt)));
  return {pass:true,coloredIntegerInterpolations:color,taggedSquaredNormIdentities:tags,maximumColors:2,maximumTags:4,maximumTagPower:2};
}
if(typeof module!=='undefined')module.exports=main;
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(main()));
