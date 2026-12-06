'use strict';

// All expectations in these tests are dyadic rationals. The largest denominators
// occur at n=5 and all arithmetic remains exact in binary64.
function check(ok,message){if(!ok)throw Error(message);}
function pop(x){let d=0;for(;x;x&=x-1)d++;return d;}
function parity(x){return pop(x)&1;}
function sign(bit){return bit?-1:1;}
function bit(x,i){return (x>>i)&1;}

function majorityChecks() {
  let testedStars=0,singletonMeans=0,sharedConditionalMeans=0,evenPairs=0,oddPairs=0;
  const profileCounts=[];
  for(let n=2;n<=5;n++){
    const N=1<<n, profiles=[], candidates=5**n;
    const potential=n<=3?Array.from({length:candidates},(_,i)=>i):
      [...new Set(Array.from({length:80},(_,i)=>(i*97+i*i*17)%candidates))];
    const a=Array.from({length:N},(_,x)=>Math.abs(n-2*pop(x))).reduce((s,v)=>s+v,0)/(n*N);
    check(n*a*a<=1,'majority correlation upper bound');
    for(let key of potential){
      const r=Array.from({length:n},()=>{const v=(key%5-2)/2;key=Math.floor(key/5);return v;});
      const w=Array.from({length:N},(_,z)=>r.reduce((p,ri,i)=>p*(1+sign(bit(z,i))*ri)/2,1));
      const meanGiven=Array.from({length:N},(_,x)=>w.reduce((s,p,z)=>s+p*Math.sign(n-2*pop(x^z)),0));
      for(let i=0;i<n;i++){
        const raw=meanGiven.reduce((s,v,x)=>s+sign(bit(x,i))*v,0)/N;
        check(raw===a*r[i],'prescribed physical singleton');
        singletonMeans++;
        for(let j=0;j<i;j++){
          // The random tie sign still has square one on each actual draw.
          let prod=0;
          for(let x=0;x<N;x++) prod+=sign(bit(x,i))*sign(bit(x,j));
          check(prod===0,'uncentered pair on odd shore');
          oddPairs++;
        }
      }
      const cond=Array.from({length:4},(_,u)=>{
        let sum=0;
        for(let x=u;x<N;x+=4)sum+=meanGiven[x];
        const actual=sum/(N/4);
        check(actual===a*(sign(bit(u,0))*r[0]+sign(bit(u,1))*r[1]),'full shared-neighbor conditional mean');
        sharedConditionalMeans++;
        return actual;
      });
      profiles.push({r,cond});
      testedStars++;
    }
    for(const y of profiles)for(const z of profiles){
      const prod=y.cond.reduce((s,v,i)=>s+v*z.cond[i],0)/4;
      // Sign pattern on xy,xz,x'y,x'z is +,+,+,-. Other edge means
      // absorb their own deterministic signs into their input bias.
      const [m1,m2,m3,m4]=[a*y.r[0],a*z.r[0],a*y.r[1],-a*z.r[1]];
      check(prod===m1*m2-m3*m4,'even-shore physical Gram formula');
      check(Math.abs(prod-m1*m2)<=a*a,'even-shore covariance bound');
      evenPairs++;
    }
    profileCounts.push(profiles.length);
  }
  return {testedStars,singletonMeans,sharedConditionalMeans,evenPairs,oddPairs,profileCounts};
}

function geometry(){
  let oddSignings=0,squares=0,coveredGraphs=0,signedGramTests=0;
  const n=3,V=1<<n;
  const edge=(x,i)=>i*4+(x%(1<<i))+((x>>(i+1))<<i);
  const allFaces=[];
  for(let x=0;x<V;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    if(!(x&((1<<i)|(1<<j))))allFaces.push([edge(x,i),edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)]);
  for(let gauge=0;gauge<1<<V;gauge++){
    let H=0;
    for(let x=0;x<V;x++)for(let i=0;i<n;i++)if(!bit(x,i)){
      const negative=parity(x&((1<<i)-1))^bit(gauge,x)^bit(gauge,x^(1<<i));
      H|=Number(!negative)<<edge(x,i);
    }
    for(const f of allFaces){check(f.reduce((v,e)=>v^bit(H,e),0)===1,'odd square');squares++;}
    oddSignings++;
  }
  for(let H=0;H<4096;H++){
    if(allFaces.some(f=>f.every(e=>bit(H,e))||f.every(e=>!bit(H,e))))continue;
    coveredGraphs++;
    for(let t=0;t<8;t++){
      let total=0;
      for(let x=0;x<V;x++){
        let sum=0;
        for(let i=0;i<n;i++)sum+=sign(bit(t,i))*sign(bit(H,edge(x,i)));
        total+=sum*sum;
      }
      check(total<=2*n*V,'translated covered-template Gram bound');
      signedGramTests++;
    }
  }
  return {oddSignings,squares,coveredGraphs,signedGramTests};
}


function orientedSupportChecks(){
  const V=8, edges=[];
  for(let x=0;x<V;x++)for(let i=0;i<3;i++)if(!bit(x,i))edges.push([x,x^(1<<i)]);
  let supports=0,weightedOrientations=0,vertexBounds=0;
  for(let mask=1;mask<1<<edges.length;mask++){
    const support=edges.filter((z,i)=>bit(mask,i)),active=Array(V).fill(true),tail=[];
    while(active.some(Boolean)){
      const d=Array(V).fill(0);
      support.forEach(([x,y])=>{if(active[x]&&active[y]){d[x]++;d[y]++;}});
      let min=-1;
      for(let u=0;u<V;u++)if(active[u]&&(min<0||d[u]<d[min]))min=u;
      check(2**d[min]<=2*support.length,'cube degeneracy orientation');
      support.forEach(([x,y],e)=>{if(active[x]&&active[y]&&(min===x||min===y))tail[e]=min;});
      active[min]=false;
    }
    for(let type=0;type<3;type++){
      const A=Array(V).fill(0),R2=Array(V).fill(0),out=Array(V).fill(0);
      let q=0;
      support.forEach(([x,y],e)=>{
        const w=type===0?1:type===1?1+(e%3):1+((7*x+y)%5);
        q+=w;R2[x]+=w*w;R2[y]+=w*w;A[tail[e]]+=w;out[tail[e]]++;
      });
      const sums=[0,0];
      for(let v=0;v<V;v++){
        check(A[v]**2<=out[v]*R2[v]&&2**out[v]<=2*q,'outgoing entropy ratios');
        sums[parity(v)]+=A[v];vertexBounds++;
      }
      check(sums[0]+sums[1]===q&&2*Math.max(...sums)>=q,'exposed shore');
      weightedOrientations++;
    }
    supports++;
  }
  return {supports,weightedOrientations,vertexBounds};
}

console.log(JSON.stringify({format:'adaptive-physical-majority-exchange-v1',moments:majorityChecks(),geometry:geometry(),orientations:orientedSupportChecks()},null,2));
