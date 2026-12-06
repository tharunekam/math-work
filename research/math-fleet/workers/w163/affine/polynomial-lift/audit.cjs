"use strict";
function audit(){
  "use strict";
  const R={polynomials:0,extensions:0,coefficientChecks:0,indicatorChecks:0,supportChecks:0,nonvacuousBudget:0,spaceCounts:0,overlapChecks:0,jansonRatioChecks:0,liftTetrahedra:0,liftFlats:0};
  let seed=16320261206>>>0;
  const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
  const check=(p,msg)=>{if(!p)throw Error(msg);};
  const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
  const choose=(n,k)=>{if(k<0||k>n)return 0n;let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;};
  const gauss=(n,k)=>{if(k<0||k>n)return 0n;let a=1n,b=1n;for(let i=0;i<k;i++){a*=((1n<<BigInt(n-i))-1n);b*=((1n<<BigInt(k-i))-1n);}return a/b;};
  const budget=(D,j)=>Number(3n*Array.from({length:Math.min(D,2*j)+1},(_,r)=>BigInt(D-r)*choose(2*j,r)).reduce((a,b)=>a+b,0n));
  const L=d=>((2**d-1)*(2**d-2))/6;
  const mob=(a,n)=>{a=Uint8Array.from(a);for(let i=0;i<n;i++)for(let v=0;v<a.length;v++)if(v>>i&1)a[v]^=a[v^(1<<i)];return a;};
  const degree=(a,n)=>{let c=mob(a,n),d=-1;for(let i=0;i<c.length;i++)if(c[i])d=Math.max(d,pop(i));return d;};
  const spaces=m=>{let out=[[{v:[0],b:[]}]];for(let j=1;j<=m;j++){let next=new Map();for(let H of out[j-1])for(let v=1;v<1<<m;v++)if(!H.v.includes(v)){let w=[...H.v,...H.v.map(x=>x^v)].sort((a,b)=>a-b),k=w.join(",");if(!next.has(k))next.set(k,{v:w,b:[...H.b,v]});}out.push([...next.values()]);}return out;};
  const coords=b=>Array.from({length:1<<b.length},(_,i)=>b.reduce((x,v,j)=>x^((i>>j&1)?v:0),0));
  const evaluate=(terms,x)=>terms.reduce((s,t)=>s^Number((x&t)===t),0);
  const verifyExtension=(m,D,fun,H)=>{
    let j=H.b.length,n=1<<m,N=1<<(2*j),h=coords(H.b),c=Array.from({length:3},()=>Array.from({length:N},()=>new Uint8Array(n)));
    let direct=new Uint8Array(n);
    for(let v=0;v<n;v++){let good=true;for(let e=1;e<=3;e++){let tab=Array.from({length:N},(_,i)=>fun(h[i&((1<<j)-1)]^((e&1)?v:0),h[i>>j]^((e&2)?v:0)));if(tab.some(Boolean))good=false;let coefficients=mob(tab,2*j);for(let i=0;i<N;i++)c[e-1][i][v]=coefficients[i];}direct[v]=Number(good);}
    let actualBudget=0;for(let a of c)for(let i=0;i<N;i++){check(a[i][0]===0,"coefficient at origin");let r=degree(a[i],m);check(r<=Math.max(-1,D-pop(i)),"coefficient degree");actualBudget+=Math.max(0,r);R.coefficientChecks++;}
    let ind=Array.from({length:n},(_,v)=>Number(c.every(a=>a.every(z=>!z[v]))));
    for(let v=0;v<n;v++){check(ind[v]===direct[v],"indicator mismatch");R.indicatorChecks++;}
    let q=degree(ind,m),s=ind.reduce((a,b)=>a+b,0),C=budget(D,j);
    check(q<=actualBudget&&actualBudget<=C&&ind[0]===1,"indicator degree budget");check(s>=2**(m-q),"nonzero support");R.supportChecks++;
    if(m>=C+j+1){let outside=H.v.reduce((x,v)=>x-ind[v],s);check(outside>=2**(m-C-1),"outside extension count");R.nonvacuousBudget++;}
    R.extensions++;
  };
  for(let m=2;m<=5;m++){
    let S=spaces(m),n=1<<m;
    for(let d=0;d<=m;d++){check(BigInt(S[d].length)===gauss(m,d),"Gaussian space count");R.spaceCounts++;}
    for(let D=0;D<=4;D++)for(let it=0;it<14;it++){
      let terms=[];for(let x=1;x<1<<(2*m);x++)if(pop(x)<=D&&(rng()%((it%3===0)?31:5)===0))terms.push(x);
      const f=(x,y)=>evaluate(terms,x|(y<<m));
      R.polynomials++;
      for(let j=0;j<=Math.min(2,m-1);j++){
        let good=S[j].filter(H=>H.v.every(x=>H.v.every(y=>f(x,y)===0)));
        for(let a=0;a<Math.min(good.length,3);a++)verifyExtension(m,D,f,good[rng()%good.length]);
      }
      for(let d=2;d<=Math.min(m,3);d++){
        let F=S[d].filter(H=>H.v.every(x=>H.v.every(y=>f(x,y)===0))),C=budget(D,d-1),A=d*(C+1);
        if(m>=C+d){check(BigInt(F.length)>=1n<<BigInt(d*(m-C-1-d)),"family size lower bound");check(BigInt(F.length)*4n*(1n<<BigInt(A))>=gauss(m,d),"density lower bound");R.spaceCounts++;}
        if(!F.length)continue;
        let delta=0n;
        for(let H of F){let hist=Array(d+1).fill(0);for(let K of F){let z=K.v.filter(x=>H.v.includes(x)).length,h=Math.log2(z);hist[h]++;if(h>=2)delta+=1n<<BigInt(L(h));}
          for(let h=1;h<=d;h++){let e=h*(m-2*d+h),a=BigInt(hist[h]),b=16n*gauss(m,d);
            // Conditional bound using actual density: count in family <= count in full Grassmannian.
            if(e>=0)a<<=BigInt(e);else b<<=BigInt(-e);
            check(a<=b,"conditioned overlap");R.overlapChecks++;
          }
        }
        // Exact upper bound on the joint ratio, before dropping h^2.
        let exps=Array.from({length:d-1},(_,i)=>{let h=i+2;return L(h)-h*(m-2*d+h);});
        let shift=Math.max(0,-Math.min(...exps)),rhs=exps.reduce((s,e)=>s+(1n<<BigInt(e+shift)),0n);
        // 16 / alpha with alpha=|F|/all. Multiply by |F|^2 and 2^shift.
        check((delta<<BigInt(shift))<=16n*gauss(m,d)*BigInt(F.length)*rhs,"exact overlap-sum bound");R.jansonRatioChecks++;
      }
    }
    // Symmetric zero-diagonal normalized graphs with arbitrary gauge.
    for(let it=0;it<20;it++){
      let a=Array.from({length:n},(_,x)=>Number(x!==0)*(rng()&1)),b=Array.from({length:n},(_,x)=>Number(x!==0)*(rng()&1)),q=Array.from({length:n},()=>rng()&1);
      let p=(x,y)=>(a[x]&b[y])^(a[y]&b[x]),g=(x,y)=>p(x,y)^q[x]^q[y];
      for(let d=2;d<=Math.min(3,m);d++){
        let F=S[d].filter(H=>H.v.every(x=>H.v.every(y=>p(x,y)===0)));
        for(let j=0;j<Math.min(F.length,4);j++){
          let H=F[rng()%F.length],V=[...H.v,...H.v.map(x=>x|n)];
          const t=(x,y,z)=>{let u=x^y,v=x^z,w=u^v;let cross=[u,v,w].filter(a=>a&n);return cross.length?g(cross[0]^n,cross[1]^n):0;};
          for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++)for(let k=j+1;k<V.length;k++)for(let l=k+1;l<V.length;l++){
            check((t(V[i],V[j],V[k])^t(V[i],V[j],V[l])^t(V[i],V[k],V[l])^t(V[j],V[k],V[l]))===0,"lift tetra parity");R.liftTetrahedra++;
          }R.liftFlats++;
        }
      }
    }
  }
  return R;
}
console.log(JSON.stringify(audit(),null,2));
