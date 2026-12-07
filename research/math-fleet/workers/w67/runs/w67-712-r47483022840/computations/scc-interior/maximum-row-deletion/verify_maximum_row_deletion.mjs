function directTests(){
  let orientations=0,covers=0,sets=0,qualifying=0,multiple=0,maximal=0,squareRepairs=0;
  const pop=i=>{let n=0;for(;i;i>>=1)n+=i&1;return n;};
  function visit(na,nb,word,seed){
    orientations++;
    const n=na+nb,first=(i,j)=>Boolean(word&(1<<(i*nb+j)));
    const sends=(a,b)=>a<na&&b>=na?first(a,b-na):a>=na&&b<na?!first(b,a-na):false;
    const p=Array.from({length:n},(_,i)=>1+(seed*(i+3)+i*i+3*i)%5);
    const V=Array.from({length:n},(_,i)=>i),A=V.filter(i=>i<na),B=V.filter(i=>i>=na);
    const sum=a=>a.reduce((s,x)=>s+x,0),mass=a=>sum(a.map(v=>p[v]));
    const U=V.map(v=>mass(V.filter(z=>sends(v,z)))),R=Math.max(...U);
    const Q=[];for(let i=0;i<na;i++)for(let j=0;j<i;j++)for(let b=na;b<n;b++)for(let c=na;c<b;c++){
      if(sends(i,b)!==sends(j,b)&&sends(i,c)!==sends(j,c)&&sends(i,b)!==sends(i,c))Q.push((1<<i)|(1<<j)|(1<<b)|(1<<c));
    }
    const all=[...new Set(Q.flatMap(q=>V.filter(i=>(q>>i)&1).map(i=>q^(1<<i))))];
    const families=new Map();
    function addFaces(f){let key=[...new Set(f)].sort((x,y)=>x-y);families.set(key.join(","),key);}
    if(Q.length<=4){function pick(t,f){if(t===Q.length){addFaces(f);return;}const q=Q[t];for(const v of V)if((q>>v)&1)pick(t+1,[...f,q^(1<<v)]);}pick(0,[]);}
    else for(let s=0;s<20;s++)addFaces(Q.map((q,k)=>{const a=V.filter(v=>(q>>v)&1);return q^(1<<a[(s+k*k+3*k)%4]);}));
    addFaces(all);
    const maskMass=f=>V.filter(v=>(f>>v)&1).reduce((s,v)=>s*p[v],1);
    for(const F of families.values()){
      covers++;
      const contains=f=>F.includes(f),M=sum(F.map(maskMass));
      for(let bits=1;bits<(1<<na);bits++){
        const X=A.filter(v=>(bits>>v)&1),other=A.filter(v=>!X.includes(v)),O=B.filter(b=>X.every(v=>sends(v,b))),I=B.filter(b=>!O.includes(b)),s=mass(O);
        if(!s)continue;
        const endpoints=[...other,...O],phi=I.length?Math.min(...I.map(z=>mass(X.filter(v=>sends(z,v))))):mass(X);
        const M1=sum(F.filter(f=>pop(f&bits)===1).map(maskMass));
        let oldOpp=0,psi=0,restricted=0;
        for(const b of O)for(const w of other)if(sends(b,w))for(const z of I)if(sends(w,z)){
          const m=p[b]*p[w]*p[z],opp=(1<<b)|(1<<w)|(1<<z);psi+=m;if(contains(opp))oldOpp+=m;
          for(const v of X)if(sends(z,v)){const q=opp|(1<<v);if(!Q.includes(q))throw Error("rooted square");
            for(const k of [b,w,z])if(contains(q^(1<<k)))restricted+=m*p[v];}
        }
        if(phi*(psi-oldOpp)>restricted||restricted>R*M1)throw Error("root accounting");
        const Mkeep=sum(F.filter(f=>V.every(v=>!(f&(1<<v))||endpoints.includes(v))).map(maskMass));
        if(M-Mkeep<M1+oldOpp)throw Error("disjoint removed faces");
        for(let t=1;t<=Math.min(5,s);t++){
          const d0=sum(V.map(v=>p[v]*Math.max(0,t-U[v])**2));
          const d1=sum(endpoints.map(v=>p[v]*Math.max(0,t-mass(endpoints.filter(a=>sends(v,a))))**2));
          const dRemoved=sum([...X,...I].map(v=>p[v]*Math.max(0,t-U[v])**2));
          if(s*(d1-d0+dRemoved)>2*t*psi)throw Error("variance transfer");
          sets++;
          if(!I.length||4*s*phi>=3*t*R){
            qualifying++;if(X.length>1)multiple++;if(psi>0)squareRepairs++;
            if(3*d1+8*Mkeep>3*d0+8*M)throw Error("multi-root conclusion");
          }
          if(X.length===1&&U[X[0]]===R){maximal++;const v=X[0],m=M1/p[v];if((3*d1+8*Mkeep)-(3*d0+8*M)>(6*t-8*p[v])*m-3*dRemoved)throw Error("maximal-row conclusion");}
        }
      }
    }
  }
  for(let n=1;n<=3;n++)for(let m=1;m<=3;m++)for(let w=0;w<(1<<(n*m));w++)visit(n,m,w,1+w%5);
  for(let k=0;k<24;k++)visit(4,4,(k*4387+3299)&65535,1+k%5);
  return {orientations,covers,sets,qualifying,multiple,maximal,squareRepairs};
}
console.log(JSON.stringify(directTests(),null,2));
