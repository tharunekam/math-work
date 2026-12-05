function primeTables(p,d) {
  const size=p**d;
  for(let code=1;code<size;code++) {
    if(code%p===0) continue;
    let tmp=code; const f=[];
    for(let k=0;k<d;k++){f.push(tmp%p);tmp=Math.floor(tmp/p);}
    let x=1; const seq=[];
    do {
      seq.push(x);
      const top=Math.floor(x/p**(d-1)); let v=0,old=x;
      for(let k=0;k<d;k++) {
        const prev=k===0?0:old%p;
        if(k>0) old=Math.floor(old/p);
        v+=((prev-top*f[k])%p+p)%p*p**k;
      }
      x=v;
    } while(x!==1);
    if(seq.length===size-1) return [seq,new Map(seq.map((x,i)=>[x,i]))];
  }
  throw Error('primitive polynomial');
}


function verify(p) {
  const [exp,lg]=primeTables(p,3),ord=p**3-1;
  const add=(x,y)=>{let z=0;for(let i=0;i<3;i++){z+=((x%p+y%p)%p)*p**i;x=Math.floor(x/p);y=Math.floor(y/p);}return z;};
  const mul=(x,y)=>x&&y?exp[(lg.get(x)+lg.get(y))%ord]:0;
  const inv=x=>exp[(ord-lg.get(x))%ord]; const neg=x=>mul(p-1,x),sub=(x,y)=>add(x,neg(y));
  const mod=x=>(x%p+p)%p,div=(x,y)=>mod(x*inv(mod(y))),F=Array.from({length:p},(_,i)=>i);
  const square=new Set(F.map(x=>mod(x*x))), theta=exp[1],t2=exp[2],mon=new Map(),roots=F.map(x=>add(theta,x)),trueH=new Set();
  for(const a of F) for(const b of F) mon.set(add(t2,add(a,mul(b,theta))),[a,b]);
  for(const a of roots) for(const b of roots) trueH.add(mul(a,inv(b)));
  const assert=(x,msg)=>{if(!x) throw Error(msg+' p='+p);};
  function Rcoeff(d,e,P0,P1) {
    let r=[0,0,0,0];
    for(let i=0;i<2;i++) for(let j=0;j<2;j++) {
      r[i+j]+=d[i]*d[j];
      for(let k=0;k<2;k++) r[i+j+k]+=P0[k]*e[i]*e[j]-P1[k]*e[i]*d[j];
    }
    return r.map(mod);
  }
  let total=0;const lengths={};
  for(const alpha of exp) {
    if(alpha<p||trueH.has(alpha)) continue;total++;
    const line=[...mon.keys()].filter(z=>mon.has(mul(z,alpha))),z0=line[0],l=sub(line[1],z0);
    const P0=mon.get(z0),P1=mon.get(line[1]),Q0=mon.get(mul(z0,alpha)),Q1=mon.get(mul(line[1],alpha));
    const P=P0.map((x,i)=>[x,mod(P1[i]-x)]),Q=Q0.map((x,i)=>[x,mod(Q1[i]-x)]);
    const rel=Q.map((row,i)=>row.map((x,j)=>mod(x-P[i][j])));
    const [d,e]=rel,[r0,r1,r2,r3]=Rcoeff(d,e,P[0],P[1]);assert(r3!==0&&e[1]!==0,'cubic leading');
    const x0=div(-e[0],e[1]),y0=mod(d[0]+d[1]*x0),B=[mod(r3*x0),mod(r3*y0)];
    const N=1+F.reduce((s,x)=>{let r=mod(((r3*x+r2)*x+r1)*x+r0);assert(r!==0,'rational 2-torsion');return s+(square.has(r)?2:0);},0);
    const coeff1=mod(r3*r1),coeff0=mod(r3*r3*r0);
    assert(mod(B[1]**2-((B[0]+r2)*B[0]+coeff1)*B[0]-coeff0)===0,'rational B point');
    function ec(P,Q) {
      if(!P)return Q;if(!Q)return P;
      let [x,y]=P,[z,w]=Q;
      if(x===z&&mod(y+w)===0)return null;
      const m=x===z?div(3*x*x+2*r2*x+coeff1,2*y):div(w-y,z-x);
      const xx=mod(m*m-r2-x-z);return [xx,mod(m*(x-xx)-y)];
    }
    let n=1,point=B;while(point!==null&&n<=N){point=ec(point,B);n++;}
    assert(point===null&&N%n===0&&n%2===1&&n>=3,'elliptic order');
    const graph=new Map();
    for(const u of F) {
      const a=mod(P[1][1]+u*e[1]),b=mod(P[0][1]+u*d[1]);
      const pc=mod(P[1][0]+u*e[0]),qc=mod(P[0][0]+u*d[0]);
      const D2=mod(a*a),D1=mod(2*a*pc-4*b),D0=mod(pc*pc-4*qc);
      const vals=F.filter(x=>!mod(D0+D1*x+D2*x*x));if(!D2)vals.push(p);
      if(!vals.length)continue;assert(vals.length===2,'regular rational branch pair');
      const [i,j]=vals;for(const [from,to] of [[i,j],[j,i]]){if(!graph.has(from))graph.set(from,[]);graph.get(from).push(to);}
    }
    const visited=new Set();let count=0;
    for(const v of graph.keys()){if(visited.has(v))continue;const pending=[v];let m=0,cycle=true;
      while(pending.length){let i=pending.pop();if(visited.has(i))continue;visited.add(i);m++;if(graph.get(i).length!==2)cycle=false;pending.push(...graph.get(i));}
      if(cycle){assert(m===n,'cycle length');count++;lengths[m]=(lengths[m]||0)+1;}
    }
    assert(count===(N/n-1)/2,'all cycle components');
  }
  return {p,total,lengths};
}
const results=[3,5,7,11,13,17,19].map(verify);
console.log(JSON.stringify(results,null,2));
