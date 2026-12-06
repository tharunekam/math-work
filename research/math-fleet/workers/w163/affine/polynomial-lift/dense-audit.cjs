"use strict";
function denseAudit(){
  "use strict";
  let R={sets:0,cubeCounts:0,degenerateCounts:0,directionCounts:0,nonvacuousDensity:0,rankChecks:0,rowClasses:0,signFlats:0,liftTetrahedra:0};
  let seed=72;const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
  const check=(x,m)=>{if(!x)throw Error(m);};
  const pow=(x,n)=>BigInt(x)**BigInt(n);
  function cubeCount(N,mask,d){
    let count=0,nondeg=0,H=new Set(),deg=0;
    const visit=(dirs,span)=>{
      if(dirs.length===d){
        if(span.length!==(1<<d))deg+=N;
        let k=span.slice().sort((a,b)=>a-b).join(",");
        for(let x=0;x<N;x++)if(span.every(v=>(mask>>BigInt(x^v))&1n)){
          count++;
          if(span.length===(1<<d)){nondeg++;H.add(k);}
        }
        return;
      }
      for(let h=0;h<N;h++){
        let next=span.includes(h)?span:[...span,...span.map(v=>v^h)];
        visit([...dirs,h],next);
      }
    };
    visit([],[0]);return{count,nondeg,H,deg};
  }
  for(let m=2;m<=4;m++){
    let N=1<<m,masks=m<=3?Array.from({length:1<<N},(_,i)=>BigInt(i)):[0n,(1n<<BigInt(N))-1n,...Array.from({length:45},()=>BigInt(rand()&65535))];
    for(let mask of masks){
      let size=Array.from({length:N},(_,i)=>Number((mask>>BigInt(i))&1n)).reduce((a,b)=>a+b,0);R.sets++;
      for(let d=1;d<=Math.min(m,3);d++){
        let q=1<<d,{count,nondeg,H,deg}=cubeCount(N,mask,d);
        check(BigInt(count)*pow(N,q-d-1)>=pow(size,q),"cube lower bound");R.cubeCounts++;
        check(BigInt(deg)<=BigInt(q-1)*pow(N,d),"dependent directions");R.degenerateCounts++;
        check(BigInt(nondeg)<=BigInt(H.size)*BigInt(N)*pow(2,d*d),"direction multiplicity");R.directionCounts++;
        for(let r=0;r<=m;r++)if(size>=2**(m-r)&&m>=r*q+d+1){
          let exp=d*(m-d)-r*q-1;
          check(BigInt(H.size)>=(1n<<BigInt(exp)),"density family bound");R.nonvacuousDensity++;
        }
      }
    }
  }
  const rank=rows=>{let basis=new Map();for(let x of rows){while(x){let p=x.toString(2).length-1;if(basis.has(p))x^=basis.get(p);else{basis.set(p,x);break;}}}return basis.size;};
  for(let m=3;m<=5;m++){
    const N=1<<m;
    for(let it=0;it<60;it++){
      let k=1+rand()%4,labels=Array.from({length:N},()=>rand()%(1<<(2*k)));
      const p=(x,y)=>{let a=labels[x],b=labels[y],s=0;for(let j=0;j<k;j++)s^=((a>>(2*j)&1)&(b>>(2*j+1)&1))^((a>>(2*j+1)&1)&(b>>(2*j)&1));return s;};
      let rows=Array.from({length:N},(_,x)=>Array.from({length:N},(_,y)=>BigInt(p(x,y))<<BigInt(y)).reduce((a,b)=>a|b,0n)),r=rank(rows),classes=new Map();
      for(let x=0;x<N;x++){if(!classes.has(rows[x]))classes.set(rows[x],[]);classes.get(rows[x]).push(x);}
      check(classes.size<=2**r,"row rank count");R.rankChecks++;
      let max=0;for(let S of classes.values()){max=Math.max(max,S.length);for(let x of S)for(let y of S)check(p(x,y)===0,"equal rows must be independent");R.rowClasses++;}
      check(max*2**r>=N,"large class");
    }
    for(let d=2;d<=Math.min(m,3);d++)for(let it=0;it<24;it++){
      let H=[0];while(H.length<1<<d){let x=rand()%N;if(!H.includes(x))H=[...H,...H.map(v=>v^x)];}
      let s=rand()%N,S=new Set(H.map(x=>x^s)),u=Array.from({length:N},()=>rand()&1);
      for(let b=0;b<=1;b++){
        const g=(x,y)=>x===y?0:(S.has(x)&&S.has(y)?u[x]^u[y]^b:0);
        let V=[...H,...H.map(x=>(x^s)|N)];
        const t=(x,y,z)=>{let a=x^y,c=x^z,cc=[a,c,a^c].filter(v=>v&N);return cc.length?g(cc[0]^N,cc[1]^N):b;};
        for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++)for(let k=j+1;k<V.length;k++)for(let l=k+1;l<V.length;l++){
          check((t(V[i],V[j],V[k])^t(V[i],V[j],V[l])^t(V[i],V[k],V[l])^t(V[j],V[k],V[l]))===0,"both-sign lift");R.liftTetrahedra++;
        }R.signFlats++;
      }
    }
  }
  return R;
}
console.log(JSON.stringify(denseAudit(),null,2));
