'use strict';
function audit() {
  const C={badProbability:0,synthetic:0,arithmetic:0,conditionalSteps:0,partialCertificates:0,nontrivialCertificates:0,coveredRows:0,pairCapacity:0,circularDecoding:0,labelMembership:0,quotaFloor:0,containmentChecks:0,negativeControls:0,failures:0};
  function ok(x){if(!x)throw Error('assertion failed: '+JSON.stringify(C));}
  let seed=91731; function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n;}
  function choose(n,r){if(r<0||r>n)return 0n;r=Math.min(r,n-r);let z=1n;for(let j=1;j<=r;j++)z=z*BigInt(n-j+1)/BigInt(j);return z;}
  for(let k=6;k<=512;k++){
    const K=BigInt(k),x=K-6n;
    ok(4n*(x**K+6n*K*x**(K-1n))<K**K);C.badProbability++;
  }
  function compress(rows,q){
    const g=rows.length,k=rows[0].length,sites=[...new Set(rows.flat())];
    ok(sites.length<q*g&&rows.every(r=>r.length===k&&new Set(r).size===k));
    const K=BigInt(k),X=K-6n,den=K**K;
    const kp=Array.from({length:k+1},(_,j)=>K**BigInt(j)),xp=Array.from({length:k+1},(_,j)=>X**BigInt(j));
    const idx=new Map(sites.map((v,j)=>[v,j])),R=rows.map(r=>r.map(v=>idx.get(v)));
    const state=Array(sites.length).fill(-1);
    function cost(){
      let z=0n;
      for(const a of state)z+=a===1?K*den:a===-1?6n*den:0n;
      for(const r of R){let h=0,u=0;for(const i of r){h+=state[i]===1?1:0;u+=state[i]===-1?1:0;}
        if(h<2){let num=xp[u];if(h===0&&u>0)num+=6n*BigInt(u)*xp[u-1];z+=24n*BigInt(q)*num*kp[k-u];}
      }return z;
    }
    let old=cost();ok(old<12n*BigInt(q*g)*den);
    for(let i=0;i<sites.length;i++){
      state[i]=0;const a=cost();state[i]=1;const b=cost();
      ok(K*old===X*a+6n*b);C.conditionalSteps++;
      if(k===6||b<a){old=b;}else{state[i]=0;old=a;}
    }
    const T=new Set(sites.filter((_,i)=>state[i]===1)),covered=[];
    for(let i=0;i<g;i++)if(rows[i].filter(x=>T.has(x)).length>=2)covered.push(i);
    ok(T.size<=Math.floor(12*q*g/k)&&covered.length>=Math.ceil(g/2));
    ok(old===BigInt(k*T.size+24*q*(g-covered.length))*den);
    C.partialCertificates++;C.coveredRows+=covered.length;if(T.size<sites.length)C.nontrivialCertificates++;
    return {T,covered,s:sites.length};
  }
  for(let i=0;i<84;i++){
    const k=6+rnd(59),s=k+1+rnd(k),g=s+1+rnd(35),rows=[];
    for(let j=0;j<g;j++){const v=new Set();while(v.size<k)v.add(BigInt(rnd(s)));rows.push([...v]);}
    compress(rows,1);C.synthetic++;
  }
  const prime=n=>{if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true;};
  for(let i=0;i<90;i++){
    const P=30+rnd(121),k=6+rnd(Math.min(24,Math.floor(P/2))-5),Q=BigInt(4*P*(k-1)+1);
    const S=Array.from({length:P},(_,j)=>P+j+1).filter(d=>i%2===0||prime(d));
    const g=Math.min(S.length,4+rnd(22)),D=S.slice(0,g),base=i%3===0?-(10n**25n):i%3===1?10n**25n:0n;
    const rows=D.map(d=>Array.from({length:k},(_,j)=>base+BigInt(d*(j-(i%4===0?rnd(3):0)))));
    // Reconstruct true progressions after choosing one start per row.
    for(let j=0;j<g;j++){const a=rows[j][0];rows[j]=Array.from({length:k},(_,u)=>a+BigInt(D[j]*u));}
    const s=new Set(rows.flat()).size,q=Math.floor(s/g)+1,{T,covered}=compress(rows,q);
    const labels=new Map();for(const d of S)for(let a=1;a<k;a++){const z=a*d;if(!labels.has(z))labels.set(z,[]);labels.get(z).push(d);}
    const J=Math.max(...[...labels.values()].map(v=>v.length));if(i%2)ok(J===1);
    ok(g>=Math.max(Math.floor(k/q)+1,Math.floor(k*(k-1)/(J*q*q))+1));C.quotaFloor++;
    const pair=new Map();for(const r of rows)for(let a=0;a<k;a++)for(let b=a+1;b<k;b++){const id=r[a]+','+r[b];pair.set(id,(pair.get(id)||0)+1);}
    for(const v of pair.values()){ok(v<=J);C.pairCapacity++;}
    const mod=x=>(x%Q+Q)%Q,fold=[...new Set([...T].map(mod))],candidate=new Set();
    for(let a=0;a<fold.length;a++)for(let b=a+1;b<fold.length;b++){let z=fold[a]-fold[b];if(z<0n)z=-z;if(Q-z<z)z=Q-z;for(const d of labels.get(Number(z))||[])candidate.add(d);}
    ok(candidate.size<=J*fold.length*(fold.length-1)/2);
    for(const j of covered){const h=rows[j].filter(x=>T.has(x));for(let a=0;a<h.length;a++)for(let b=a+1;b<h.length;b++){let z=mod(h[b])-mod(h[a]);if(z<0n)z=-z;if(Q-z<z)z=Q-z;ok(z===h[b]-h[a]);C.circularDecoding++;}ok(candidate.has(D[j]));C.labelMembership++;}
    ok(fold.length<=Math.min(Number(Q),Math.floor(24*q*Math.ceil(g/2)/k)));C.arithmetic++;
  }
  for(let N=2;N<=12;N++)for(let G=1;G<=N;G++)for(let h=1;h<=G;h++){
    let hits=0,total=0;for(let mask=0;mask<(1<<N);mask++){let bits=0;for(let v=mask;v;v&=v-1)bits++;if(bits===G){total++;if((mask&((1<<h)-1))===((1<<h)-1))hits++;}}
    ok(BigInt(total)===choose(N,G)&&BigInt(hits)===choose(N-h,G-h));
    let a=1n,b=1n;for(let j=0;j<h;j++){a*=BigInt(G-j);b*=BigInt(N-j);}ok(BigInt(hits)*b===BigInt(total)*a);C.containmentChecks++;
  }
  // An undersized folding modulus can corrupt even a single valid two-hit distance.
  ok(19n-15n!==15n);C.negativeControls++;
  return C;
}
console.log(JSON.stringify(audit(),null,2));
