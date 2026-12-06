"use strict";
const assert=require("node:assert/strict");

function parity(x) {
  let z=0;
  while(x){z^=1;x&=x-1;}
  return z;
}
function bits4(x) {
  return [0,1,2,3].map(i=>(x>>i)&1);
}
function add4(x) {return x.reduce((s,a)=>s+a,0);}
function edgeId(n,x,i) {
  return i*(2**(n-1))+(x&((1<<i)-1))+((x>>(i+1))<<i);
}
function faceSides(x,i,j) {
  return [[x,i],[x^(1<<j),i],[x,j],[x^(1<<i),j]];
}
function faceMask(edge,n,x,i,j) {
  return faceSides(x,i,j).reduce((s,[y,k],h)=>s+(edge[edgeId(n,y,k)]<<h),0);
}
function checkLocalSwitch(){
  const counts={oldPatterns:0,phaseTests:0,clauseTests:0};
  for(let m=0;m<15;m++){
    const old=bits4(m),d=add4(old);counts.oldPatterns++;
    const adjacent=(old[0]!==old[1])&&(old[2]!==old[3]);
    for(let base=0;base<4;base++)for(let phase=0;phase<4;phase++){
      const a=(base^phase)&1,b=((base^phase)>>1)&1;
      const w=[old[0]^a,old[1]^a^1,old[2]^b,old[3]^b^1];
      const c=add4(w);
      assert.equal(d%2,c%2);
      if(!adjacent)assert.ok(c>0&&c<4);
      if(adjacent){
        const h=old[0]^(base&1),k=old[2]^((base>>1)&1);
        assert.equal(c===4,phase===((1^h)+2*(1^k)));
        assert.equal(c===0,phase===(h+2*k));
        assert.equal(c===2,parity(phase)=== (1^h^k));counts.clauseTests++;
      }
      counts.phaseTests++;
    }
  }
  return counts;
}
function coveredFour(){
  const mask=0xe7dbe77e>>>0,n=4;
  const edge=Uint8Array.from({length:32},(_,e)=>(mask>>>e)&1);
  let faces=0;const count=[],transverse=[];
  for(let i=0;i<n;i++){
    let e=0,h=0;
    for(let x=0;x<16;x++)if(!((x>>i)&1)){
      const y=edge[edgeId(n,x,i)];e+=y;h+=(2*y-1)*(1-2*parity(x));
    }
    count.push(e);transverse.push(h);assert.equal(e,6);assert.equal(h,0);
    for(let j=i+1;j<n;j++)for(let x=0;x<16;x++)if(!(x&((1<<i)|(1<<j)))){
      assert.equal(add4(bits4(faceMask(edge,n,x,i,j))),3);faces++;
    }
  }
  return {mask:mask.toString(16),count,transverse,faces};
}
function lockedCodeExample(){
  const n=14,N=2**n,controls=[12,13],E=n*N/2;
  const edge=new Uint8Array(E),forbid=new Uint8Array(N),tests=[];
  // The background is a covered square-free graph: the later row flips
  // whenever the earlier of two axes is traversed.
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!((x>>i)&1))
    edge[edgeId(n,x,i)]=1-parity(x&((1<<i)-1));
  const pools=[];
  function plant(x,i,j,pattern,aux,pool){
    const sides=faceSides(x,i,j),base=[x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)];
    const sites=new Set(base),kept=[];
    for(let k=0;k<4;k++){
      const [a,u]=sides[k],b=a^(1<<u),w=aux[k];
      if((pattern>>k)&1)kept.push([a,u]);
      else {
        sites.add(a^(1<<w));sites.add(b^(1<<w));
        kept.push([a,w],[a^(1<<w),u],[b,w]);
      }
    }
    if([...sites].some(y=>forbid[y]))return false;
    assert.equal(sites.size,4+2*(4-add4(bits4(pattern))));
    for(const y of sites){forbid[y]=1;for(let u=0;u<n;u++)edge[edgeId(n,y,u)]=0;}
    for(const [y,u] of kept)edge[edgeId(n,y,u)]=1;
    pool.push({x,i,j,pattern});tests.push({x,i,j,pattern});
    return true;
  }
  for(let i=0;i<n;i+=2){
    const j=i+1,pool=[],aux=Array.from({length:n},(_,k)=>k).filter(k=>k!==i&&k!==j).slice(0,4);
    pools.push(pool);
    for(let layer=0;layer<4;layer++){
      const base=layer<<12;
      if(base&((1<<i)|(1<<j)))continue;
      for(let m=0;m<15;m++){
        let found=false;
        for(let trial=0;trial<N;trial++){
          const x=(trial*137+389*m+1049*layer+541*i)%N;
          if((x&((1<<i)|(1<<j)))||(x>>12)!==layer)continue;
          if(plant(x,i,j,m,aux,pool)){found=true;break;}
        }
        assert.ok(found);
      }
    }
  }
  const histogram=()=>{
    const h=[0,0,0,0,0];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)
      if(!(x&((1<<i)|(1<<j))))h[add4(bits4(faceMask(edge,n,x,i,j)))]++;
    assert.equal(h[4],0);return h;
  };
  const before=histogram();
  for(const s of tests)assert.equal(faceMask(edge,n,s.x,s.i,s.j),s.pattern);
  // Complete a genuinely saturated extension by trying every missing edge.
  let added=0;
  function blocked(x,i){
    for(let j=0;j<n;j++)if(j!==i&&edge[edgeId(n,x,j)]
      &&edge[edgeId(n,x^(1<<j),i)]&&edge[edgeId(n,x^(1<<i),j)])return true;
    return false;
  }
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!((x>>i)&1)){
    const e=edgeId(n,x,i);
    if(!edge[e]&&!blocked(x,i)){edge[e]=1;added++;}
  }
  const after=histogram();
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!((x>>i)&1))
    assert.ok(edge[edgeId(n,x,i)]||blocked(x,i));
  for(const s of tests)assert.equal(faceMask(edge,n,s.x,s.i,s.j),s.pattern);
  let pairs=0,witnesses=0;
  for(const pool of pools){
    const {i,j}=pool[0];
    // Every affine function of the control coordinates that ignores its
    // own bit is tested, with the constant term in bit 2 of the code.
    const words=k=>Array.from({length:8},(_,v)=>v).filter(v=>
      !controls.some((a,z)=>a===k&&((v>>z)&1)));
    const ev=(w,x)=>((w>>2)&1)^parity((w&3)&(x>>12));
    for(const u of words(i))for(const v of words(j))if(u||v){
      let hits=0;
      for(const s of pool){
        const out=faceSides(s.x,i,j).map(([y,k])=>edge[edgeId(n,y,k)]^ev(k===i?u:v,y));
        if(add4(out)===4)hits++;
      }
      assert.ok(hits>0);pairs++;witnesses+=hits;
    }
  }
  return {dimension:n,protectedFaces:tests.length,sites:forbid.reduce((a,b)=>a+b,0),
    before,added,after,nonzeroCodewordPairs:pairs,fullWitnesses:witnesses};
}

// Check the two extreme symmetric phases (zero and all off-diagonal
// entries), their restriction identities, and all Hessians on Q2/Q3.
function testSpectral(n){
  const N=2**n,E=n*N/2,axes=[...Array(n).keys()];
  const pairs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  const choose=(a,b)=>b<0||b>a?0:b===0?1:b===1?a:a*(a-1)/2;
  const pop=x=>{let h=0;while(x){x&=x-1;h++;}return h;};
  let gramPairs=0,projected=0,finiteMoments=0,sharpNoise=0,unconditioned=0;
  for(let graph=0;graph<2**E;graph++){
    const sig=axes.map(i=>Array.from({length:N},(_,x)=>2*((graph>>edgeId(n,x,i))&1)-1));
    const walsh=sig.map(w=>Array.from({length:N},(_,S)=>
      w.reduce((z,s,x)=>z+s*(1-2*parity(x&S)),0)));
    const af=Array.from({length:n},()=>Array(n).fill(0)),cf=af.map(r=>r.slice());
    for(const [i,j] of pairs)for(let x=0;x<N;x++){
      const di=sig[i][x]!==sig[i][x^(1<<j)],dj=sig[j][x]!==sig[j][x^(1<<i)];
      if(di&&dj)af[i][j]++;
      if(!di&&!dj)cf[i][j]++;
    }
    for(let mask=0;mask<2**pairs.length;mask++){
      const B=axes.map(()=>0);
      for(let k=0;k<pairs.length;k++)if((mask>>k)&1){
        const [i,j]=pairs[k];B[i]|=1<<j;B[j]|=1<<i;
      }
      for(const [i,j] of pairs){
        const value=sig[i].reduce((z,a,x)=>z+a*sig[j][x]*(1-2*parity(x&(B[i]^B[j]))),0);
        assert.ok(Math.abs(value)<=(((B[i]>>j)&1)?af:cf)[i][j]);
        gramPairs++;
      }
    }
    const counts=Array(n).fill(0);
    for(const i of axes)for(let S=0;S<N;S++)if(!((S>>i)&1))
      counts[pop(S)]+=walsh[i][S]**2;
    const faceDen=N*pairs.length;
    const adj=pairs.reduce((z,[i,j])=>z+af[i][j],0);
    const con=pairs.reduce((z,[i,j])=>z+cf[i][j],0);
    assert.equal(2*faceDen*counts.reduce((z,t,k)=>z+k*t,0),
      (n-1)*n*N*N*(faceDen+adj-con));unconditioned++;
    for(const far of [false,true]){
      const d=far?adj:con;
      for(let l=0;l<n;l++){
        const num=counts.reduce((z,t,k)=>z+choose(far?k:n-1-k,l)*t,0);
        const den=n*N*N*choose(n-1,l);
        const diff=Math.max(0,(l+1)*num-den);
        assert.ok(diff*2*faceDen<=den*(l+1)*l*d);
        assert.ok(diff**2*faceDen<=den**2*(l+1)**2*d);
        finiteMoments++;
      }
      // At rho=1/2 all terms have an integer common denominator.
      const num=counts.reduce((z,t,k)=>z+t*(2**(far?k:n-1-k)),0);
      const benchmark=(N-1)*N*N,den=n*N*N*(N/2);
      const gap=Math.max(0,num-benchmark);
      assert.ok(4*faceDen*gap<=den*(n-1)*d);
      assert.ok(gap**2*faceDen<=den**2*d);
      if(d===0&&num===benchmark){
        assert.ok(counts.every(z=>z===N*N));
        assert.equal(adj+con,0);sharpNoise++;
      }
      for(let J=1;J<N;J++){
        const m=pop(J);
        for(const i of axes)if((J>>i)&1){
          let sum=0;
          for(let z=0;z<N;z++)if(!(z&J)){
            let coef=0;
            for(let x=J;;x=(x-1)&J){
              coef+=sig[i][x|z]*(1-2*parity(x&(far?(J^(1<<i)):0)));
              if(!x)break;
            }
            sum+=coef**2;
          }
          const global=walsh[i].reduce((v,h,S)=>v+
            ((S&J)===(far?(J^(1<<i)):0)?h*h:0),0);
          assert.equal(sum*2**(n-m),global);projected++;
        }
      }
    }
  }
  return {n,graphs:2**E,gramPairs,projected,finiteMoments,sharpNoise,firstInfluence:unconditioned};
}

process.stdout.write(JSON.stringify({spectral:[2,3].map(testSpectral),local:checkLocalSwitch(),covered:coveredFour(),
  locked:lockedCodeExample()},null,2)+"\n");
