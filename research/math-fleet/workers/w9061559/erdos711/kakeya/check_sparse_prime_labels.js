"use strict";
function audit(){
  let seed=0x711a90b1;
  function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  function ck(x,m){if(!x)throw Error(m)}
  function gcd(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a)}
  const mod=(a,b)=>((a%b)+b)%b;
  const divs=n=>Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);
  const phi=n=>Array.from({length:n},(_,i)=>i+1).filter(i=>gcd(i,n)===1).length;
  const s={families:0,rows:0,richPartitions:0,groupMembershipChecks:0,goodPhaseChecks:0,markedPaths:0,distinctFibres:0,fibreChecks:0,offDiagonalChecks:0,weightedEndpointChecks:0,slopeTests:0,slopeMajorants:0,rectangleCongruenceChecks:0,rectangleSolutions:0,exceptionalOrderChecks:0,quotientSummationChecks:0,failures:0};
  function family(X,L,Q,rows,H){
    s.families++;s.rows+=rows.length;
    let sites=new Map();
    rows.forEach((r,i)=>{
      ck(r.d>X/2&&r.d<=X&&r.d%r.q===0&&Q.includes(r.q),"direction");
      r.s=Array.from({length:L},(_,j)=>r.a+j*r.d);r.set=new Set(r.s);
      for(const z of r.s){if(!sites.has(z))sites.set(z,[]);sites.get(z).push(i)}
    });
    ck(new Set(rows.map(r=>r.d)).size===rows.length,"distinct directions");
    let all=[...sites.keys()],V=new Set(all.filter(z=>sites.get(z).length>=H)),good=new Map(),energies=new Map();
    for(const q of Q){
      let G=rows.filter(r=>r.d%q===0),inc=0,bad=0,phaseBad=new Map();
      const D=z=>sites.get(z).filter(i=>rows[i].d%q===0).length;
      for(const z of all){let h=D(z);inc+=h;
        if(2*h>=H){bad+=h;let a=mod(z,q);phaseBad.set(a,(phaseBad.get(a)||0)+h)}
        ck(G.filter(r=>mod(r.a,q)===mod(z,q)&&r.set.has(z)).length===h,"rescaled phase group");s.groupMembershipChecks++;
      }
      ck(inc===G.length*L&&[...phaseBad.values()].reduce((a,b)=>a+b,0)===bad,"rich partition");s.richPartitions++;
      let W=[...V].filter(z=>2*D(z)<H);good.set(q,new Set(W));
      for(let a=0;a<q;a++){
        const Wa=W.filter(z=>mod(z,q)===a);
        ck(H*Wa.length<=2*(rows.length-G.length)*(1+Math.floor((L-1)/q)),"phase diagonal");s.goodPhaseChecks++;
      }
      let off=0,weighted=0,unrestricted=0;
      for(let d=Math.floor(X/2)+1;d<=X;d++)if(d%q===0){
        for(const x of W)for(const w of W)if(x!==w&&mod(x-w,d)===0){
          unrestricted++;let nx=sites.get(x).length-D(x),nw=sites.get(w).length-D(w);
          ck(2*nx>=H&&2*nw>=H,"good endpoint slopes");weighted+=nx*nw;s.weightedEndpointChecks++;
        }
      }
      for(let i=0;i<rows.length;i++)if(rows[i].q===q){
        let r=rows[i],Wa=W.filter(z=>mod(z-r.a,q)===0),E=0,O=0;
        for(const x of Wa)for(const w of Wa){
          if(mod(x-w,r.d)===0){E++;if(x!==w)off++}
          if(mod(w-2*x+r.a,r.d)===0)O++;
        }
        ck(O*O<=2*E*E,"phase Cauchy");energies.set(i,O);
      }
      ck(off<=unrestricted&&H*H*unrestricted<=4*weighted,"off-diagonal expansion");s.offDiagonalChecks++;
    }
    let outputs=new Map();
    for(let e=0;e<rows.length;e++){
      const r=rows[e],q=r.q,W=good.get(q);
      for(let i=0;i<L;i++)for(let j=0;j<L;j++)if(i!==j&&(i+j)%2===0){
        const u=r.s[i],w=r.s[j],x=r.s[(i+j)/2];
        if(!W.has(x)||!W.has(w)||!V.has(u))continue;
        for(const d of sites.get(u))if(d!==e&&rows[d].q===q){
          ck(mod(x-rows[d].a,q)===0&&mod(w-rows[d].a,q)===0&&mod(w-2*x+rows[d].a,rows[d].d)===0&&2*x-w===u,"marked phase and recovery");
          let key=[d,x,w].join(",");if(!outputs.has(key))outputs.set(key,{d,x,w,es:new Set()});
          ck(!outputs.get(key).es.has(e),"path duplicate");outputs.get(key).es.add(e);s.markedPaths++;
        }
      }
    }
    let per=new Map();
    for(const {d,x,w,es} of outputs.values()){
      let u=2*x-w,actual=rows.filter(r=>r.set.has(u)&&r.set.has(w)).length;
      ck(es.size<=actual&&rows[d].set.has(u),"actual fibre");per.set(d,(per.get(d)||0)+1);s.fibreChecks++;
    }
    for(const [d,n]of per)ck(n<=energies.get(d),"outputs charge");
    s.distinctFibres+=outputs.size;
  }
  for(let j=0;j<24;j++){
    let b=j%2===0?0:10**10+j;
    family(120,8,[3,5,7],[
      {d:63,q:3,a:b},{d:66,q:3,a:b},{d:95,q:5,a:b},{d:98,q:7,a:b},
      {d:65,q:5,a:b+126},{d:70,q:5,a:b+126},{d:77,q:7,a:b+126},
      {d:80,q:5,a:b+252},{d:85,q:5,a:b+252},{d:91,q:7,a:b+252}],4);
  }
  for(let t=0;t<120;t++){
    let X=36+rand(90),L=6+rand(7),Q=[2,3,5],rows=[];
    for(let d=Math.floor(X/2)+1;d<=X;d++){
      let qs=Q.filter(q=>d%q===0);
      if(qs.length&&rand(4)!==0){let q=qs[rand(qs.length)],a=rand(60)-30;
        if(t%4===0)a=-d*rand(3);if(t%7===0)a+=10**10;
        rows.push({d,q,a})}
    }
    family(X,L,Q,rows,2+rand(4));
  }
  function F(U,e,l,v){let r=mod(e*v,l);if(!r)return U;return Math.min(U,Math.ceil(l/(2*Math.min(r,l-r))))}
  for(let j=0;j<100;j++){
    const Q=j%2?[2,3,5]:[3,5,7],q=Q[rand(Q.length)],t=1+rand(5),N=t*q,U=t+1,X=Math.max(...Q)*N+rand(40)+1;
    const E=Array.from({length:X},(_,i)=>i+1).filter(e=>e%q!==0&&Q.some(p=>p!==q&&e%p===0));
    const A=Array.from({length:N},(_,v)=>E.reduce((sum,e)=>sum+F(U,e,N,v),0));
    for(let v=0;v<N;v++){
      let l=N/gcd(N,v),unit=v/gcd(N,v),sum=0;
      for(const p of Q)if(p!==q){
        let g=gcd(p,l),period=l/g,cap=Math.floor(X/p),total=0,base=0;
        for(let h=1;h<=cap;h++)total+=F(U,p*h,l,unit);
        for(let h=1;h<=period;h++)base+=F(U,p*h,l,unit);
        ck(total<=Math.ceil(cap/period)*base,"slope residue envelope");
        sum+=total;s.slopeMajorants++;
      }
      ck(A[v]<=sum,"union envelope");
    }
    let count=0;
    for(const e of E)for(const f of E){
      let offset=mod(e*e+3*f+e*f+j,N);
      for(let i=0;i<U;i++)for(let h=0;h<U;h++){
        if(mod(e*i-f*h-offset,N)===0)count++;
        s.rectangleCongruenceChecks++;
      }
    }
    ck(N*count<=A.reduce((sum,x)=>sum+x*x,0),"orthogonality majorant");
    s.rectangleSolutions+=count;s.slopeTests++;
    const dd=divs(N);let exceptional=0,rhs=0,J=Q.length;
    for(const l of dd){let g=Q.filter(p=>p!==q&&l%p===0).length;exceptional+=phi(l)*g*g*(N/l)**2}
    for(const p of Q)if(p!==q&&t%p===0)rhs+=J*dd.length*N*N/p;
    ck(exceptional<=rhs,"exceptional character orders");s.exceptionalOrderChecks++;
    let L=1+rand(50);
    for(const p of Q){let total=0;for(let u=p;u<=2*L;u+=p)total+=u+L;
      ck(p*total<=6*L*L,"quotient multiples sum");s.quotientSummationChecks++}
  }
  ck(s.markedPaths>0,"positive control");
  return s;
}
if(require.main===module) process.stdout.write(JSON.stringify(audit(),null,2)+"\n");
module.exports={audit};
