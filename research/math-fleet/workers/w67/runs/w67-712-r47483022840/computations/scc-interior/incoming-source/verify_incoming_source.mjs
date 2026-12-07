function sourceDiagnostic(){
  const prices=[[14,20],[18,15],[16,16],[20,20],[40,40]];
  let tested=0,tight=0,improved=0,sourceTests=0,maxRows=0,nonemptyRooted=0,squareCases=0;
  function word(a,b,h){
    let state=h>>>0;function random(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state;}
    const A=Array.from({length:a},(_,i)=>i),B=Array.from({length:b},(_,i)=>i+a),V=[...A,...B],side=u=>u<a?A:B,opp=u=>u<a?B:A;
    function arc(u,v){const z=u<a?u+(v-a)*a:v+(u-a)*a;return !!(h&(1<<z))===(u<a);}
    const cycles=[];
    for(let x of A)for(let y of A)if(x<y)for(let u of B)for(let v of B)if(u<v){const w=arc(x,u)?[x,u,y,v]:[x,v,y,u];if(w.every((n,k)=>arc(n,w[(k+1)%4])))cycles.push(w);}
    if(cycles.length)squareCases++;
    for(let mode=0;mode<3;mode++){const faces=new Map();function key(w,j){return [w[j],w[(j+1)%4],w[(j+2)%4]].join(",");}
      for(const w of cycles){if(w.some((_,j)=>faces.has(key(w,j))))continue;const j=mode===0?0:mode===1?random()%2:random()%4;faces.set(key(w,j),[w[j],w[(j+1)%4],w[(j+2)%4]]);}
      if(cycles.some(w=>!w.some((_,j)=>faces.has(key(w,j)))))throw Error("cover");
      for(let sw=0;sw<3;sw++){const p=V.map(()=>1+random()%8),sum=(v,f)=>v.reduce((s,i)=>s+f(i),0),O=V.map(i=>sum(opp(i),v=>arc(i,v)?p[v]:0)),In=V.map(i=>sum(opp(i),v=>arc(v,i)?p[v]:0)),massA=sum(A,i=>p[i]),massB=sum(B,i=>p[i]),ms=V.map(()=>0),mt=V.map(()=>0);let M=0;
        for(let [i,j,k] of faces.values()){ms[i]+=p[j]*p[k];mt[i]+=p[j]*p[k];mt[j]+=p[i]*p[k];mt[k]+=p[i]*p[j];M+=p[i]*p[j]*p[k];}
        for(const t of [2,4,6,8,12]){if(Math.min(massA,massB)<t)continue;
          const r=O.map(o=>Math.max(t-o,0)),D=sum(V,i=>p[i]*r[i]**2),I=V.map(i=>sum(opp(i),j=>arc(j,i)?p[j]*r[j]:0));
          for(const [a10,b10]of prices){const hd=60*(60-a10)*(60-b10),hn=(a10+b10)*hd/20-a10*a10*(60-a10)-b10*b10*(60-b10);
            let loss=0,upperTwice=0,oldloss=0;for(let i of V){const H=i<a?a10:b10,C=80-(i<a?b10:a10),Q=Math.min(t,In[i]);const term=H*Math.min(2*Q*ms[i],p[i]*Q*(2*t-Q))-2*C*p[i]*ms[i];loss+=term;
              const upper=p[i]*(2*t-Q)*Math.max(0,H*Q-C*p[i]);upperTwice+=upper;oldloss+=t*p[i]*Math.max(0,H*t-C*p[i]);
              if(term>upper)throw Error("incoming upper");sourceTests++;}
            const l=BigInt(hd)*BigInt(20*(3*D+8*M)+loss)-BigInt(20*t**3)*BigInt(hn);if(l<0n)throw Error("source price");tested++;if(l===0n)tight++;if(upperTwice<oldloss)improved++;}
          const R=Math.max(...O);if(R<t)continue;
          for(let v of V)if(O[v]===R){const N=opp(v).filter(j=>arc(v,j)),J=opp(v).filter(j=>arc(j,v)),oth=side(v).filter(i=>i!==v);
            const W=sum(oth,i=>p[i]*sum(J,j=>arc(i,j)?p[j]:0)),Psi=sum(oth,i=>p[i]*sum(N,j=>arc(j,i)?p[j]:0)*sum(J,j=>arc(i,j)?p[j]:0));
            let Mo=0;for(let z of faces.values())if(N.includes(z[0])&&oth.includes(z[1])&&J.includes(z[2]))Mo+=z.reduce((k,u)=>k*p[u],1);
            const rr=sum(J,j=>p[j]*I[j]),den=sum(oth,i=>p[i]);if(t*den*Psi<t*W*W+R*den*rr||Psi>Mo+R*mt[v])throw Error("rooted-square sandwich");maxRows++;if(Psi)nonemptyRooted++;}
        }
      }
    }
  }
  for(const [a,b,cap]of [[2,2,16],[2,3,64],[3,3,512],[3,4,192],[4,4,192]])
    for(let i=0;i<cap;i++)word(a,b,a*b<=9?i:((Math.imul(40503,i)+11563)&((1<<(a*b))-1)));
  return{orientationCount:976,orientationWithSquare:squareCases,priceComparisons:tested,exactEqualities:tight,strictUpperLossImprovements:improved,individualLossComparisons:sourceTests,maximumRootComparisons:maxRows,nonzeroRootedSquareComparisons:nonemptyRooted};
}
function marginalDiagnostic(){
  let comparisons=0,improved=0;
  for(const [A,C]of [[13,59],[16,64],[20,66],[40,40]])for(let Q=0;Q<=8;Q++)for(let P=0;P<=16;P++)for(let M=0;M<=10;M++)for(let V=M;V<=10;V++){
    const K=16-Q,Z=Math.min(16*M,K*P),gap=Math.max(0,K*A*Q-32*C*V),lhs=4*C*K*(A*Q*Z-16*C*P*M),rhs=K*K*A*A*Q*Q-gap*gap;
    if(!Number.isSafeInteger(lhs)||!Number.isSafeInteger(rhs)||lhs>rhs)throw Error("marginal envelope");comparisons++;if(gap)improved++;
  }
  return{stationaryScalarEnvelopeComparisons:comparisons,positiveCapImprovements:improved};
}
console.log(JSON.stringify({...sourceDiagnostic(),...marginalDiagnostic()},null,2));
