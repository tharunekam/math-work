// Reproducible finite-precision checks; not a substitute for the kernel or the general proof.
function replay(){
  // Exact arithmetic in (Z/2^m)[alpha,pi]/(alpha^2+alpha+1,pi^e-2).
  // f=1 omits alpha. Low digits are the canonical pi-adic digits.
  let seed=0x1327d50;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  const results=[];let failures=0;
  for(const [e,f,m] of [[1,1,7],[1,2,5],[3,1,3],[3,2,3],[5,1,3],[5,2,3],[7,1,3]]){
    const M=2**m, L=e*f, cap=e*m;
    const mod=x=>((x%M)+M)%M;
    const zero=()=>Array(L).fill(0);
    const add=(x,y)=>x.map((a,i)=>mod(a+y[i]));
    const sub=(x,y)=>x.map((a,i)=>mod(a-y[i]));
    const scale=(x,c)=>x.map(a=>mod(a*c));
    const mul=(x,y)=>{
      const z=zero();
      for(let i=0;i<e;i++)for(let j=0;j<e;j++){
        let k=i+j,c=1;if(k>=e){k-=e;c=2}
        const a=x[i*f],b=f===2?x[i*f+1]:0,d=y[j*f],g=f===2?y[j*f+1]:0;
        z[k*f]+=c*(a*d-b*g);
        if(f===2)z[k*f+1]+=c*(a*g+b*d-b*g);
      }
      return z.map(mod);
    };
    const digit=(x,k)=>{if(k>=cap)return 0;const i=k%e,b=Math.floor(k/e);
      return ((x[i*f]>>b)&1)+(f===2?2*((x[i*f+1]>>b)&1):0)};
    const val=x=>{for(let k=0;k<cap;k++)if(digit(x,k))return k;return cap};
    const sqF=x=>f===1?x:[0,1,3,2][x];
    const q=(u,v)=>add(sub(mul(u,u),scale(mul(u,v),2)),scale(mul(v,v),2));
    const grade=(u,v)=>{
      const a=val(u),b=val(v),k=Math.min(2*a,e+2*b);
      if(k>=cap)return null;
      return [k,2*a<e+2*b?digit(u,a):digit(v,b)];
    };
    const normGrade=(u,v)=>{
      const t=q(u,v),k=val(t);if(k>=cap)return null;
      const lead=digit(t,k);const d=[...Array(2**f).keys()].find(d=>sqF(d)===lead);
      return [k,d];
    };
    const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
    const assert=(b,context)=>{if(!b){failures++;throw Error(JSON.stringify(context))}};
    let normChecks=0, invisible=0, blockChecks=0, visibleConfigs=0, gradesSeen=0;
    const rand=()=>Array.from({length:L},()=>((rnd()>>>8)%M));
    const decode=j=>Array.from({length:L},()=>{let a=j%M;j=Math.floor(j/M);return a});
    const count=M**L;
    const samples=count<=512?count*count:24000;
    for(let j=0;j<samples;j++){
      const u=count<=512?decode(Math.floor(j/count)):rand(),v=count<=512?decode(j%count):rand();
      const predicted=grade(u,v), actual=normGrade(u,v);
      assert(same(predicted,actual),{e,f,m,u,v,predicted,actual});
      normChecks++;if(!actual)invisible++;
    }
    const prefix=(x,k)=>Array.from({length:k},(_,i)=>digit(x,i)).join("");
    const group=(site,k,d)=>{
      const [u,v]=site;
      if(k%2===0){
        const a=k/2,b=Math.max(0,Math.ceil((k-e)/2)),z=digit(u,a),mate=z^d;
        return [prefix(u,a)+"/"+prefix(v,b)+"/"+Math.min(z,mate),z>mate];
      }
      const b=(k-e)/2,a=Math.floor(k/2)+1,z=digit(v,b),mate=z^d;
      return [prefix(u,a)+"/"+prefix(v,b)+"/"+Math.min(z,mate),z>mate];
    };
    for(let run=0;run<200;run++){
      const S=Array.from({length:10},()=>[rand(),rand()]);const edges=[],G=new Map();
      for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){
        const u=sub(S[i][0],S[j][0]),v=sub(S[i][1],S[j][1]),g=normGrade(u,v);
        if(g)G.set(g.join(":"),g);
        edges.push([i,j,g]);
      }
      if(edges.every(x=>x[2]))visibleConfigs++;
      gradesSeen+=G.size;
      for(const [k,d] of G.values()){
        const groups=S.map(s=>group(s,k,d));
        for(const [i,j,g] of edges){
          const test=groups[i][0]===groups[j][0]&&groups[i][1]!==groups[j][1];
          assert(test===same([k,d],g),{e,f,m,k,d,i,j,g,groups});
          blockChecks++;
        }
      }
    }
    results.push({e,f,m,normChecks,invisible,visibleConfigs,gradesSeen,blockChecks});
  }
  return {rings:results,totalNormChecks:results.reduce((a,b)=>a+b.normChecks,0),totalBlockChecks:results.reduce((a,b)=>a+b.blockChecks,0),totalVisibleConfigs:results.reduce((a,b)=>a+b.visibleConfigs,0),failures};
}
console.log(JSON.stringify(replay(),null,2));
