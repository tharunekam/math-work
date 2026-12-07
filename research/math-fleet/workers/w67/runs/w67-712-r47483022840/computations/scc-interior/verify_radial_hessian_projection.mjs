import assert from "node:assert/strict";

function run(){
  const result={orientations:0,thresholds:0,coordinateChecks:0,sideGramChecks:0,gramTests:0,singularGlobal:0,singularPartGram:0};
  const sum=a=>a.reduce((x,y)=>x+y,0),range=n=>Array.from({length:n},(_,i)=>i);
  for(const [m,n] of [[2,2],[2,3],[3,3],[3,4]]){
    const N=m+n,ids=range(N),left=range(m),right=range(n).map(i=>m+i);
    for(let mask=0;mask<2**(m*n);mask++){
      result.orientations++; const p=ids.map(i=>1+(7*i+mask*3+i*mask)%5),adj=ids.map(()=>ids.map(()=>false));
      for(const i of left)for(const j of right){const x=Boolean(mask&(1<<(i*n+j-m)));adj[i][j]=x;adj[j][i]=!x;}
      const U=ids.map(i=>sum(ids.map(j=>adj[i][j]?p[j]:0))),faces=new Set();
      for(const i of left)for(const k of left)if(k>i)for(const j of right)for(const l of right)if(l>j&&adj[i][j]===adj[k][l]&&adj[i][j]!==adj[i][l]&&adj[i][j]!==adj[k][j]){
        const v=[i,j,k,l],omit=(mask+2*i+j*k+l)%4;faces.add(v.filter((_,t)=>t!==omit).sort((a,b)=>a-b).join(","));
      }
      const F=ids.map(()=>ids.map(()=>0)),M=ids.map(()=>0);let MA=0,MB=0;
      for(const key of faces){const f=key.split(",").map(Number),w=f.reduce((z,i)=>z*p[i],1);if(f[1]<m)MA+=w;else MB+=w;
        for(const i of f){M[i]+=w/p[i];for(const j of f)if(i!==j)F[i][j]+=w/(p[i]*p[j]);}}
      for(const t of [2,5,8]){result.thresholds++;
        const active=ids.map(i=>U[i]<t||(U[i]===t&&(mask+i)%2===0)),r=ids.map(i=>Math.max(0,t-U[i])),K=8;
        const G=ids.map(i=>ids.map(j=>sum(ids.map(u=>active[u]&&adj[u][i]&&adj[u][j]?p[u]:0))));
        const s=ids.map(i=>G[i][i]),I=ids.map(i=>sum(ids.map(u=>adj[u][i]?p[u]*r[u]:0)));
        const C=ids.map(i=>sum(ids.map(j=>(i<m)===(j<m)?p[j]*F[i][j]:0)));
        const Q=ids.map(i=>ids.map(j=>6*(G[i][j]-(adj[i][j]?r[i]:0)-(adj[j][i]?r[j]:0))+K*F[i][j]));
        const X=ids.map(i=>sum(left.map(j=>Q[i][j]*p[j]))),Y=ids.map(i=>sum(right.map(j=>Q[i][j]*p[j])));
        const delta=ids.map(i=>K*M[i]-6*I[i]+3*r[i]*r[i]);
        for(const i of ids){const own=6*t*s[i]-6*I[i]+K*C[i],other=6*I[i]-6*t*r[i]-K*C[i]+2*delta[i];assert.equal(i<m?X[i]:Y[i],own);assert.equal(i<m?Y[i]:X[i],other);assert.equal(X[i]+Y[i],6*t*(s[i]-r[i])+2*delta[i]);result.coordinateChecks++;}
        const Z=sum(ids.map(i=>p[i]*r[i])),h=part=>sum(part.map(i=>active[i]?p[i]:0)),d=part=>sum(part.map(i=>p[i]*delta[i]));
        const DA=d(left),DB=d(right),AA=sum(left.map(i=>p[i]*X[i])),AB=sum(left.map(i=>p[i]*Y[i])),BB=sum(right.map(i=>p[i]*Y[i]));
        assert.equal(3*(AA-6*t*t*h(right)+4*t*Z),2*(2*DA-DB));assert.equal(3*(BB-6*t*t*h(left)+4*t*Z),2*(2*DB-DA));assert.equal(3*(AB+2*t*Z),2*(DA+DB));
        assert.equal(sum(left.map(i=>p[i]*(s[i]-r[i]))),t*h(right)-Z);assert.equal(sum(right.map(i=>p[i]*(s[i]-r[i]))),t*h(left)-Z);result.sideGramChecks++;
      }
    }
  }
  const dot=(u,v)=>u.reduce((s,x,j)=>s+x*v[j],0),plus=(u,v,k)=>u.map((x,j)=>x+k*v[j]);
  const ge0=x=>assert.ok(Number.isSafeInteger(x)&&x>=0);let seed=197;
  const rnd=()=>{seed=(1664525*seed+1013904223)>>>0;return seed;},vec=()=>range(4).map(()=>rnd()%7-3);
  for(let i=0;i<8192;i++){
    const a=vec(),b=i%7===0?a.map(x=>-x):i%5===0?a:vec(),v=vec(),w=vec(),p=plus(a,b,1),d=plus(v,w,-1);
    const H=dot(p,p),V=dot(d,d),aa=dot(a,a),bb=dot(b,b),ab=dot(a,b),u=dot(a,d),t=dot(b,d);
    if(H===0)result.singularGlobal++;if(aa*bb===ab*ab)result.singularPartGram++;
    const y=dot(v,p),z=dot(w,p);ge0(H*dot(v,v)-y*y);ge0(H*V-(y-z)**2);
    ge0((H*dot(v,v)-y*y)*(H*dot(w,w)-z*z)-(H*dot(v,w)-y*z)**2);
    ge0((aa*bb-ab*ab)*V-(bb*u*u-2*ab*u*t+aa*t*t));
    for(const [x,j] of [[-2,1],[1,3],[0,-2]])ge0(V-2*x*u-2*j*t+x*x*aa+2*x*j*ab+j*j*bb);
    result.gramTests++;
  }
  return result;
}
console.log(JSON.stringify(run(),null,2));
