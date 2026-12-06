/* Deterministic exact integer regression for NearFullCrossGapRigidity.md. Run with node. Large moment-curve rows are B3 by no-carry power-sum uniqueness modulo a prime >3. All products in this test are safe integers. */
function verify(){
  const out={rows:0,tripleSums:0,shiftFibres:0,adjacentFibres:0,primitiveFibres:0,primitiveRecords:0,rookChecks:0,centroidChecks:0,independentTransportChecks:0,nearFullCases:0,nearFullCells:0,cliqueAlternative:0,concentratedAlternative:0};
  const ok=(x,msg)=>{if(!x)throw Error(msg)};
  let seed=480041;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const moment=p=>Array.from({length:p},(_,i)=>i+3*p*((i*i)%p)+9*p*p*((i*i*i)%p)).sort((a,b)=>a-b);
  const diff=P=>{const D=new Map();for(const a of P)for(const b of P)if(a!==b){ok(!D.has(a-b),"unique signed gap");D.set(a-b,[a,b])}return D};
  const diam=P=>Math.max(...P)-Math.min(...P);
  const sum=P=>P.reduce((a,b)=>a+b,0);
  const b3=P=>{const s=new Set();for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++)for(let k=j;k<P.length;k++){const z=P[i]+P[j]+P[k];ok(!s.has(z),"B3");s.add(z);out.tripleSums++}};
  const pairKey=(a,b)=>a<=b?`${a},${b}`:`${b},${a}`;
  function small(P){
    b3(P);out.rows++;const p=P.length,H=diam(P),D=diff(P),g=[...D.keys()],F=new Map();
    for(const d of g)for(const e of g)if(d!==e){const t=d-e;let z=F.get(t);if(!z)F.set(t,z=[]);z.push(d)}
    for(const [t,C] of F){
      out.shiftFibres++;const c=C.length;const cs=new Set(C);ok(cs.size===c,"distinct common neighbors");
      ok(2*sum(C)===c*t,"centroid");for(const x of C)ok(cs.has(t-x),"central symmetry");
      out.centroidChecks++;
      if(D.has(t)){
        out.adjacentFibres++;const [a,b]=D.get(t);const want=new Set();
        for(const z of P)if(z!==a&&z!==b){want.add(a-z);want.add(z-b)}
        ok(want.size===c&&C.every(x=>want.has(x))&&c===2*(p-2),"adjacent fiber");
      }else{
        out.primitiveFibres++;
        const groups=new Map();
        for(const x of C){const [a,c0]=D.get(x),[d,b]=D.get(x-t);
          const A=new Set([a,b]),B=new Set([c0,d]);ok([...A].every(z=>!B.has(z)),"primitive signs disjoint");
          const k=pairKey(a,b)+"|"+pairKey(c0,d);if(!groups.has(k))groups.set(k,{A,B,points:[]});
          groups.get(k).points.push(x);
        }
        const usedA=new Set(),usedB=new Set();
        for(const {A,B,points} of groups.values()){
          out.primitiveRecords++;ok([...A].every(z=>!usedA.has(z))&&[...B].every(z=>!usedB.has(z)),"same-sign disjoint");
          A.forEach(z=>usedA.add(z));B.forEach(z=>usedB.add(z));
          const w=new Set();for(const a of A)for(const b of B)w.add(a-b);
          ok(w.size===points.length&&points.every(z=>w.has(z)),"rectangular group");
        }
        ok(c*(2*H+Math.abs(t))<=4*p*H,"nonedge arithmetic codegree");
      }
      for(let i=0;i<c;i++)for(let j=0;j<i;j++){const [a,b]=D.get(C[i]),[u,v]=D.get(C[j]);ok(D.has(C[i]-C[j])===(a===u||b===v),"rook equivalence");out.rookChecks++}
      const W=[];for(const x of C)if(W.every(w=>!D.has(w-x)))W.push(x);
      const w=W.length;if(w){for(const u of [0,t]){
        const A=new Set(),B=new Set();for(const x of W){const [a,b]=D.get(u-x);A.add(a);B.add(b)}
        ok(A.size===w&&B.size===w,"independent row labels");
        ok(Math.abs(w*u-sum(W))<=H*(p-w),"row complement mass");
      }
      ok(w*Math.abs(t)<=2*H*(p-w),"two-row transport");out.independentTransportChecks++}
    }
  }
  for(const q of [5,7,11,13,17,19]){
    const P=moment(q);for(let j=0;j<5;j++){const n=Math.min(q,3+rnd(10));const S=P.slice();for(let k=S.length-1;k>0;k--){const l=rnd(k+1);[S[k],S[l]]=[S[l],S[k]]}small(S.slice(0,n).sort((a,b)=>a-b))}
  }
  small([0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]);
  function near(P,U,V){
    const p=P.length,H=diam(P),D=diff(P);ok(U.length===p&&V.length===p&&new Set(U).size===p&&new Set(V).size===p,"sizes");
    const mU=U.map(u=>V.reduce((a,v)=>a+(!D.has(u-v)?1:0),0)),mV=V.map(v=>U.reduce((a,u)=>a+(!D.has(u-v)?1:0),0));
    const M=sum(mU);ok(M===sum(mV),"missing count");if(100*M>p*p)return;
    out.nearFullCases++;out.nearFullCells+=p*p;
    const GU=U.filter((_,i)=>mU[i]*mU[i]<=M),GV=V.filter((_,i)=>mV[i]*mV[i]<=M);
    ok((p-GU.length)**2<=M&&(p-GV.length)**2<=M,"bad counts");
    function adjacent(S){for(let i=0;i<S.length;i++)for(let j=0;j<i;j++)if(D.has(S[i]-S[j]))return [S[i],S[j]];return null}
    let X=U,Y=V,good=adjacent(GU);if(!good){good=adjacent(GV);X=V;Y=U}
    if(good){
      out.cliqueAlternative++;const [u,v]=good,[a,b]=D.get(u-v),W=Y.filter(y=>D.has(u-y)&&D.has(v-y));
      const K1=new Set(P.map(z=>z+u-a)),K2=new Set(P.map(z=>u+b-z));const C1=W.filter(y=>K1.has(y)),C2=W.filter(y=>K2.has(y));
      ok(C1.length+C2.length===W.length,"two clique partition");
      const K=C1.length>=C2.length?K1:K2;
      ok(X.filter(x=>!K.has(x)).length*p<=4*M&&Y.filter(y=>!K.has(y)).length*p<=4*M,"near-full reconstruction");
    }else{
      out.concentratedAlternative++;
      for(const [X,Y] of [[GU,GV],[GV,GU]])for(let i=0;i<X.length;i++)for(let j=0;j<i;j++){
        const u=X[i],v=X[j],W=Y.filter(y=>D.has(u-y)&&D.has(v-y)),w=W.length;
        ok(w>0&&w*Math.abs(u-v)<=2*H*(p-w),"good pair contraction");
      }
    }
  }
  for(const p of [101,127,257,503]){
    const P=moment(p),H=diam(P);for(let j=0;j<4;j++){
      const K=P.map(x=>(j%2? -x:x)+2*H+j*17),U=K.slice(),V=K.slice();
      const k=Math.min(Math.floor(p/250),j);for(let i=0;i<k;i++){U[i]=10*H+i*H;V[p-1-i]=-10*H-i*H}
      near(P,U,V);
    }
  }
  return out;
}
console.log(JSON.stringify(verify(),null,2));
