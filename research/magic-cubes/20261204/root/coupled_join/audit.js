function audit(files,N=4096){
  const assert=(b,m)=>{if(!b)throw Error(m)}, ps=[11,17,29,307,311,313],mod=(a,p)=>(a%p+p)%p;
  let s=0x91e4025b;
  function draw(n){s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)%n}
  const seq=[];
  for(const r of [7,9,10]){
    const local=JSON.parse(files[`local${r}.json`].text),base=JSON.parse(files[`base${r}.json`].text);
    const D=BigInt(files[`base${r}.json`].text.match(/"D"\s*:\s*(\d+)/)[1]);
    const U=files[`gram${r}.log`].text.split("\n")[0].slice(1,-1).split(";").map(row=>row.split(",").map(Number));
    const R=r===7?local.representatives:[local.coset], seen=new Set(),vecs=[];
    while(vecs.length<N){let j=draw(R.length),z=Array.from({length:r},()=>draw(5)-2),key=j+":"+z.join(",");if(seen.has(key))continue;seen.add(key);
      // Compute ordinary coefficients directly by summing each native lattice generator.
      const q=R[j].slice();for(let k=0;k<r;k++)for(let i=0;i<r;i++)q[i]+=z[k]*local.kernel[k][i];
      const v=U.map(row=>row.reduce((sum,x,i)=>sum+x*q[i],0));vecs.push(v)
    }
    const data=Array.from({length:N},()=>[]);
    for(const p of ps){
      const Dp=Number(D%BigInt(p));assert(Dp!==0,"bad prime");
      // Independent inverse computation by a residue search.
      const inv=Array(p).fill(0);for(let a=1;a<p;a++){for(let b=1;b<p;b++)if(a*b%p===1){inv[a]=b;break}assert(inv[a]!==0,"not prime")}
      function add(A,B){
        if(!A)return B;if(!B)return A;
        const [x,y]=A,[u,v]=B;
        if(x===u&&mod(y+v,p)===0)return null;
        const den=x===u?2*y:u-x,num=x===u?3*x*x:v-y;
        const m=mod(num*inv[mod(den,p)],p),w=mod(m*m-x-u,p),t=mod(-y+m*(x-w),p);
        assert(mod(t*t-w*w*w+432*Dp*Dp,p)===0,"off curve");return [w,t]
      }
      function red(s){let [a,b="1"]=s.split("/");let p0=BigInt(p);return [Number((BigInt(a)%p0+p0)%p0),Number(BigInt(b)%p0)]}
      const G=base.ordinary.map(([x,y])=>{let [a,b]=red(x),[c,d]=red(y);if(!b){assert(!d,"asymmetric pole");return null}assert(d,"asymmetric pole");return [mod(a*inv[b],p),mod(c*inv[d],p)]});
      // Direct repeated addition table for ordinary generators, not transformed native generators.
      const M=G.map((P,k)=>{
        const m=Math.max(...vecs.map(v=>Math.abs(v[k]))), tab=new Map([[0,null]]);
        for(let i=1;i<=m;i++){let A=add(tab.get(i-1),P);tab.set(i,A);tab.set(-i,A&&[A[0],mod(-A[1],p)])}return tab
      });
      for(let i=0;i<N;i++){
        let P=null;for(let k=0;k<r;k++)P=add(P,M[k].get(vecs[i][k]));
        const [A,B]=P?[mod(36*Dp+P[1],p),mod(36*Dp-P[1],p)]:[p-1,1];
        assert(A||B,"not projective");data[i].push([A,B]);
      }
    }
    seq.push(data);
  }
  const pair=(x,p)=>{const [a,b]=x;if(!b)return p;for(let t=0;t<p;t++)if((t*b-a)%p===0)return t;throw Error("no ratio")};
  const labels=seq.map(A=>A.map(row=>row.map((x,i)=>pair(x,ps[i]))));
  // Alternate two-level bucket index at p=29 and p=307 only. Compute
  // required third labels by searching all projective possibilities.
  const keys=[2,3],table=keys.map(k=>{let p=ps[k],T=[];for(let a=0;a<=p;a++){let row=[];for(let b=0;b<=p;b++){let a1=a===p?1:a,a2=a===p?0:1,b1=b===p?1:b,b2=b===p?0:1,x=a1*b1%p,y=a2*b2%p;
    let t=-1;if(x||y){if(!x)t=p;else{for(let c=0;c<p;c++)if((x*c-y)%p===0){t=c;break}}assert(t!==-1,"bad projective target")}row.push(t)
  }T.push(row)}return T});
  const index=new Map(), bySecond=new Map();
  for(let i=0;i<N;i++){
    const a=labels[0][i][2],b=labels[0][i][3];if(!index.has(a))index.set(a,new Map());let row=index.get(a);if(!row.has(b))row.set(b,[]);row.get(b).push(i);
    if(!bySecond.has(b))bySecond.set(b,[]);bySecond.get(b).push(i);
  }
  const direct=(a,b,c,k)=>{const p=ps[k];return mod(a[k][0]*b[k][0]*c[k][0]-a[k][1]*b[k][1]*c[k][1],p)===0};
  let counts=[0,0,0], screened=0, boundary=0, pairs=0;const controls=[];
  function check(A,j,k){for(let i of A){screened++;let a=seq[0][i],b=seq[1][j],c=seq[2][k];assert(direct(a,b,c,2)&&direct(a,b,c,3),"bucket miss");
    if(!direct(a,b,c,0)||!direct(a,b,c,1))continue;counts[0]++;
    if(!direct(a,b,c,4))continue;counts[1]++;if(controls.length<5)controls.push([i,j,k]);if(direct(a,b,c,5))counts[2]++;
  }}
  for(let j=0;j<N;j++)for(let k=0;k<N;k++){
    pairs++;const b=labels[1][j],c=labels[2][k],x=table[0][b[2]][c[2]],y=table[1][b[3]][c[3]];
    if(x===-1&&y===-1){boundary++;for(let row of index.values())for(let A of row.values())check(A,j,k)}
    else if(x===-1){boundary++;let A=bySecond.get(y);if(A)check(A,j,k)}
    else{let row=index.get(x);if(!row)continue;if(y===-1){boundary++;for(let A of row.values())check(A,j,k)}else{let A=row.get(y);if(A)check(A,j,k)}}
  }
  return {N,pairs,triples:N**3,primes:ps,index_primes:[29,307],directly_screened_triples:screened,counts_after_4_5_6_primes:counts,boundary_paths:boundary,positive_sieve_controls:controls,scope:"Independent implementation with original ordinary coefficient vectors, repeated addition, inverse-by-residue, alternate bucket order and direct cross multiplication; not independent human review."}
}
