function verifyFlexibleDeletion(){
  const sum=a=>a.reduce((u,v)=>u+v,0),pop=x=>x?1+pop(x&(x-1)):0;
  let orientations=0,covers=0,tests=0,nonCommon=0,partialRepair=0,positiveRootDeficit=0,removedColumn=0,contractions=0;
  function visit(na,nb,word,seed){
    orientations++;const n=na+nb,V=Array.from({length:n},(_,i)=>i),As=V.slice(0,na),Bs=V.slice(na);
    const p=V.map(i=>1+((seed+2)*(i+1)+i*i)%4);
    const f=(i,j)=>Boolean(word&(1<<(i*nb+j-na)));
    const arc=(i,j)=>i<na&&j>=na?f(i,j):j<na&&i>=na?!f(j,i):false;
    const mass=S=>sum(S.map(v=>p[v])),U=V.map(v=>mass(V.filter(z=>arc(v,z)))),R=Math.max(...U);
    const squares=[];for(let i=0;i<na;i++)for(let j=0;j<i;j++)for(let b=na;b<n;b++)for(let c=na;c<b;c++)
      if(arc(i,b)===arc(j,c)&&arc(i,c)===arc(j,b)&&arc(i,b)!==arc(i,c))squares.push([i,j,b,c]);
    const mask=a=>a.reduce((v,i)=>v|(1<<i),0);
    const families=new Map();
    for(let k=0;k<4;k++){let arr=[...new Set(squares.map((q,j)=>mask(q)&~(1<<q[(k+j+seed)%4])))].sort((a,b)=>a-b);families.set(arr.join(","),arr);}
    let all=[...new Set(squares.flatMap(q=>q.map(v=>mask(q)&~(1<<v))))].sort((a,b)=>a-b);families.set(all.join(","),all);
    const weight=f=>V.filter(v=>f&(1<<v)).reduce((s,v)=>s*p[v],1);
    for(const F of families.values()){
      covers++;const M=sum(F.map(weight));
      for(let bits=1;bits<1<<na;bits++)for(let obits=1;obits<1<<nb;obits++){
        const X=As.filter(v=>bits&(1<<v)),left=As.filter(v=>!X.includes(v)),O=Bs.filter(v=>obits&(1<<(v-na))),I=Bs.filter(v=>!O.includes(v)),s=mass(O);
        const P=Object.fromEntries(Bs.map(b=>[b,mass(X.filter(v=>arc(b,v)))]));
        const T=Object.fromEntries(O.flatMap(b=>I.map(z=>[b+","+z,mass(X.filter(v=>arc(z,v)&&arc(v,b)))])));
        for(let t=1;t<=Math.min(4,s);t++){
          const rr=v=>Math.max(0,t-U[v]),D=sum(V.map(v=>p[v]*rr(v)**2)),DX=sum(X.map(v=>p[v]*rr(v)**2));
          const K=z=>3*p[z]*(Math.max(0,t-U[z]+P[z])**2-rr(z)**2);
          const base=3*t*R,scale=base*s;let upper=-3*scale*DX+scale*sum(O.map(K)),upperRows=upper,Y=[],partial=false;
          for(const z of I){
            let repair=0,rowUpper=0;
            for(const b of O){
              const q=T[b+","+z],missing=Math.max(0,base-4*s*q);
              const w=mass(left.filter(v=>arc(b,v)&&arc(v,z)));
              const row=Math.min(U[b]-P[b],mass(left)-U[z]+P[z]);
              const weak=Math.max(0,base-4*s*Math.max(0,P[z]-P[b]));
              repair+=6*t*p[b]*p[z]*w*missing;rowUpper+=6*t*p[b]*p[z]*row*weak;
              if(missing>0&&missing<base&&w)partial=true;
            }
            if(repair>rowUpper)throw Error("degree-only repair");
            let keep=scale*K(z),del=repair-3*scale*p[z]*rr(z)**2,delRow=rowUpper-3*scale*p[z]*rr(z)**2;
            if(del<keep)Y.push(z);
            upper+=Math.min(keep,del);upperRows+=Math.min(keep,delRow);
          }
          const keep=[...left,...Bs.filter(z=>!Y.includes(z))],keepMask=mask(keep);
          const Dp=sum(keep.map(v=>p[v]*Math.max(0,t-mass(keep.filter(a=>arc(v,a))))**2));
          const Mp=sum(F.filter(f=>(f&keepMask)===f).map(weight));
          if(scale*(3*Dp+8*Mp-3*D-8*M)>upper||upper>upperRows)throw Error("flexible weighted deletion");
          tests++;if(O.some(b=>P[b]>0))nonCommon++;if(partial)partialRepair++;if(DX>0)positiveRootDeficit++;if(Y.length)removedColumn++;if(upper<=0)contractions++;
        }
      }
    }
  }
  for(let n=1;n<=3;n++)for(let m=1;m<=3;m++)for(let w=0;w<1<<(n*m);w++)visit(n,m,w,w%7);
  for(let i=0;i<6;i++)visit(4,4,(i*3781+5373)&65535,i);
  return {orientations,covers,tests,nonCommon,partialRepair,positiveRootDeficit,removedColumn,contractions};
}
console.log(JSON.stringify(verifyFlexibleDeletion(),null,2));
