export function replaySeven(records) {
  const m=7,phi=Array(7).fill(1n),keep=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a;};
  const plus=(a,b)=>keep(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n)));
  const negate=a=>a.map(c=>-c), sub=(a,b)=>plus(a,negate(b));
  const mul=(a,b)=>{if(!a.length||!b.length)return [];let r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return keep(r);};
  const reduce=a=>{let r=keep(a.slice());while(r.length>=phi.length){const c=r.at(-1),n=r.length-7;for(let i=0;i<7;i++)r[n+i]-=c*phi[i];keep(r);}return r;};
  const clr=t=>{while(t.length&&t.at(-1).length===0)t.pop();return t;};
  const P=(a,b)=>clr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>plus(a[i]??[],b[i]??[])));
  const raw=t=>t.map(r=>keep(r.map(BigInt))),R=(a,b)=>P(a,b.map(negate));
  const M=(a,b)=>{if(!a.length||!b.length)return [];const r=Array.from({length:a.length+b.length-1},()=>[]);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=plus(r[i+j],mul(a[i],b[j]));return clr(r);};
  const equal=(a,b)=>R(a,b).every(row=>reduce(row).length===0), C=a=>[a], W=[[],[1n]], U=[1n], z=i=>[...Array(i).fill(0n),1n];
  const h=(v)=>v<3?M(C(sub(sub([2n],z(v+1)),z(m-v-1))),W):R(P(C(negate(z(m-v+3))),M(C([2n]),W)),M(C(z(v-3)),M(W,W)));
  const A=sub(U,z(6)),B=sub(U,z(1)),C2=sub(U,z(5)),D2=sub(U,z(2)),D=sub(mul(A,D2),mul(B,C2));
  const F=(a)=>{const [t,j]=a;if(t==="zero")return W;if(t==="linear")return R(W,C(z(j)));if(t==="negative")return P(W,C(z(j)));if(t==="square")return R(M(W,W),C(z(j)));throw Error("bad factor");};
  let total=0,prior=-1;
  for(const o of records){const [i,j,k]=o.anchor,n=10*j+k;if(i!==3||n!==++prior)throw Error("wrong anchor order");
    const x=R(M(R(h(j),h(i)),C(D2)),M(R(h(k),h(i)),C(B))),y=R(M(R(h(k),h(i)),C(A)),M(R(h(j),h(i)),C(C2)));
    const center=M(x,y),outside=R(center,M(M(C(D),W),M(C(D),W)));
    if(o.siteID===-3||o.siteID===-2){if(!equal(o.siteID===-3?center:outside,[]))throw Error("false observer identity");continue;}
    const E=(t,lab)=>{const dx=M(C(mul(D,z(t))),W),dy=M(C(mul(D,z(m-t))),W);return R(M(R(x,dx),R(y,dy)),M(M(C(mul(D,D)),W),h(lab)));};
    const g=raw(o.g),fac=o.phase.reduce((t,a)=>M(t,F(a)),C(U));
    if(!equal(E(0,i),M(fac,g)))throw Error("false original factorization");
    if(o.siteID===-1){if(!BigInt(o.c)||!equal(M(g,C(o.mu.map(BigInt))),C([BigInt(o.c)])))throw Error("zero purported constant");continue;}
    if(o.witnesses.length!==10||o.siteID<3||o.siteID>=m)throw Error("incorrect number of fourth-site labels");
    for(let label=0;label<10;label++){const v=o.witnesses[label],e=raw(v.e),l=v.lam.map(BigInt);
      if(!equal(E(o.siteID,label),e)||!equal(P(M(raw(v.U),g),M(raw(v.V),e)),C(l))||!equal(C(mul(l,v.mu.map(BigInt))),C([BigInt(v.c)]))||!BigInt(v.c))throw Error("false characteristic-zero dual certificate");
      total++;
    }
  }
  if(prior!==99||total!==890)throw Error("incomplete real seven-root coverage");return total;
}
