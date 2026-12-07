"use strict";
const P=5,mod=x=>(x%P+P)%P,zero=()=>[0,0,0,0,0],add=(a,b)=>a.map((v,i)=>v+b[i]),mul=(a,b)=>{let c=zero();for(let i=0;i<P;i++)for(let j=0;j<P;j++)c[(i+j)%P]+=a[i]*b[j];return c};
const stab=(a,s)=>a.map((_,i)=>a[mod(i-s)]);
const equal=(a,b)=>a.every((v,i)=>v-b[i]===a[0]-b[0]);
const abs2=m=>{let a=zero();for(let x=0;x<P;x++)for(let y=0;y<P;y++)a[mod(x-y)]+=m[x]*m[y];return a};
const lower=m=>{if(m[1]!==m[4]||m[2]!==m[3])throw Error("nonreal squared amplitude");const u=m[1]-m[2];return 2000*m[0]-1000*(m[1]+m[2])+u*(u<0?2237:2236)};
let expansions=0, cond=0, lifted=0,checks=0,coal=0, vary=0, highInte=0,certificate=null;
for(let seed=1;seed<=12;seed++){
  let st=seed*104729+1;const get=()=>{st=(st*16807)%2147483647;return st/2147483647};
  const original=Array.from({length:P},()=>Array.from({length:P},()=>Array.from({length:P},()=>get()<0.70?1:0)));
  let rows=[];
  for(let j=0;j<P;j++){
    const M=Array.from({length:P},()=>Array(P).fill(0));
    const A=Array.from({length:P},()=>Array.from({length:P},zero));
    for(let z=0;z<P;z++)for(let u=0;u<P;u++){
      const line=Array.from({length:P},(_,x)=>original[u][x][z]*original[(u+j)%P][x][z]);
      for(let x=0;x<P;x++)for(let y=0;y<P;y++){
        if(!(line[x]&&line[y]))continue;
        M[mod(x-y)][z]++;
        for(let k=0;k<P;k++)A[z][k][mod(k*(x-y))]++;
      }
    }
    for(let h=0;h<P;h++)for(let z=0;z<P;z++){
      let terms=zero();for(let k=0;k<P;k++)terms=add(terms,stab(A[z][k],k*h));
      let rhs=zero();rhs[0]=P*M[h][z];if(!equal(terms,rhs))throw Error("raw positive-definite decomposition");expansions++;
    }
    const W=Array.from({length:P},()=>Array.from({length:P},zero));
    for(let t=0;t<P;t++)for(let z=0;z<P;z++)for(let k=0;k<P;k++)for(let l=0;l<P;l++)W[t][mod(k-l)]=add(W[t][mod(k-l)],mul(A[z][k],A[mod(z-t)][l]));
    for(let t=0;t<P;t++){
      let row=zero();for(let k=0;k<P;k++)row=add(row,W[t][k]);
      const exact=row[0]-row[1];if(!equal(row,[exact,0,0,0,0])||exact<0||exact>P**7)throw Error("conditional mass");
      cond++;
    }
    const qScores=Array.from({length:P},()=>Array(P).fill(0));
    for(let h=0;h<P;h++)for(let s=0;s<P;s++){
      let d=zero();for(let t=0;t<P;t++)for(let k=0;k<P;k++)d=add(d,stab(W[t][k],k*h-s*t));
      let main=zero();for(let z=0;z<P;z++)main[mod(-s*z)]+=M[h][z];const b=abs2(main);
      if(!equal(d,b.map(v=>P**2*v)))throw Error("character-square mixture");
      qScores[h][s]=lower(b);lifted++;
    }
    const phi=qScores.map((v,h)=>{const order=[1+mod(h+j)%4,1,2,3,4];return order.reduce((x,y)=>v[y]>v[x]?y:x,order[0])});
    rows.push({phi,qScores});
  }
  for(let u=0;u<rows.length;u++)for(let v=u+1;v<rows.length;v++){
    const a=rows[u],b=rows[v];
    if(new Set(a.phi).size>1&&new Set(b.phi).size>1)vary++;
    for(let mask=1;mask<1<<P;mask++){
      const theta=Array.from({length:P},(_,k)=>(mask>>k&1)*(1+(k+u+v)%3));
      const sum=theta.reduce((x,y)=>x+y,0);
      let frac=Infinity;for(let h=0;h<P;h++)if(theta[h])frac=Math.min(frac,a.qScores[h][a.phi[h]],b.qScores[h][b.phi[h]]);
      if(frac<=0)continue;
      let E=0,U=0;for(let x=0;x<P;x++)for(let y=0;y<P;y++)for(let z=0;z<P;z++){
        const d=mod(x+y-z),m=theta[x]*theta[y]*theta[z]*theta[d];U+=m;
        if(mod(a.phi[x]+a.phi[y]-a.phi[z]-a.phi[d])===0&&mod(b.phi[x]+b.phi[y]-b.phi[z]-b.phi[d])===0)E+=m;
      }
      const den=2000*P**6;
      if(BigInt(E*P)*BigInt(den)**8n<BigInt(frac)**8n*BigInt(sum)**4n)throw Error("joint graph-energy bound");
      checks++;if(E<U){coal++;if(!certificate&&theta.every(x=>x>0))certificate={seed,rows:[u,v],maps:[a.phi,b.phi],theta,balancedWeight:U,jointlyRespectedWeight:E,liftedSquaredSignalLower:[frac,den]};}highInte=Math.max(highInte,E);
    }
  }
}
console.log(JSON.stringify({prime:P,actualThreeDimensionalIndicators:12,positiveRawSidelengthExpansions:expansions,exactConditionalMasses:cond,exactModulatedMixtureIdentities:lifted,certifiedJointWeightedGraphInequalities:checks,mapsVaryingInBothComponents:vary,nontrivialSimultaneousRestrictions:coal,largestRespectedWeight:highInte,witness:certificate},null,2));
