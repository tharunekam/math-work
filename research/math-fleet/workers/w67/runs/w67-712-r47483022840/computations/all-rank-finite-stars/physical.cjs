'use strict';
// Exact finite stars and all collision patterns, enumerated on actual edge families.
function choose(n,k) {
  if (k<0 || k>n) return 0n;
  let value=1n;
  for(let i=1;i<=k;i++) value=value*BigInt(n-i+1)/BigInt(i);
  return value;
}
function pop(x) {let s=0;while(x){x&=x-1;s++}return s}
function fact(n) {let s=1n;for(let i=2;i<=n;i++)s*=BigInt(i);return s}
function run() {
  const c={families:0,exhaustiveFamilies:0,ranks:[],hostSizes:[],centralVisits:0,
    inducedSetVisits:0,markedSamples:0,edgeTests:0,finitePowerTests:0,rawMomentTests:0,
    sharpCollisionTests:0,singleLeafEqualities:0,strictImprovements:0};
  const stir=[[1n]];
  for(let k=1;k<=12;k++){const p=stir[k-1],s=[];for(let j=0;j<=k;j++)s[j]=(p[j-1]||0n)+BigInt(j)*(p[j]||0n);stir.push(s)}
  let seed=712 >>> 0;
  function next() {seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  for(let n=1;n<=9;n++) {
    const sets=Array.from({length:n+1},()=>[]);
    for(let x=0;x<2**n;x++)sets[pop(x)].push(x);
    for(let u=1;u<=Math.min(8,n);u++) {
      const r=u-1, m=n-r, E=sets[u], I=sets[r], all=2**n-1;
      // A central mask and the possible single-vertex extensions are defined without the sampled union.
      const sites=I.map(C=>Array.from({length:n},(_,v)=>1<<v).filter(v=>!(C&v)).map(v=>C|v));
      const fixed=E.length<=10, samples=fixed?2**E.length:23;
      for(let h=0;h<samples;h++) {
        const F=new Set(E.filter((e,i)=>fixed?!!(h&(1<<i)):
          h===0?false:h===1?true:h===2?!!(e&1):h===3?!(e&1):h===4?pop(e&85)%2===0:
          h===5?pop(e&7)>=Math.min(u,2):(next()>>>16)%19<h-5));
        c.families++;if(fixed)c.exhaustiveFamilies++;
        if(!c.ranks.includes(u))c.ranks.push(u);if(!c.hostSizes.includes(n))c.hostSizes.push(n);
        const counts=sites.map(edges=>edges.filter(e=>F.has(e)).length);
        const M=BigInt(I.length),b=choose(n,u), a=BigInt(F.size), mB=BigInt(m);
        assert(counts.reduce((x,y)=>x+y,0)===u*F.size,'link degree handshake');
        c.centralVisits+=I.length;
        const distinct=[M];
        for(let k=1;k<=m;k++) {
          let stars=0n,vol=0n;
          for(const T of sets[r+k]) {
            c.inducedSetVisits++;
            // Independent union-first enumeration via all submasks, followed by literal edge queries.
            for(let C=T;;C=(C-1)&T) {
              if(pop(C)===r) {
                let L=T^C,yes=true;
                while(L){const z=L&-L;L^=z;c.edgeTests++;if(!F.has(C|z))yes=false}
                vol++;c.markedSamples++;if(yes)stars++;
              }
              if(!C)break;
            }
          }
          assert(vol===choose(r+k,r)*choose(n,r+k)&&vol===M*choose(m,k),'sample volume');
          assert(stars===counts.reduce((s,d)=>s+choose(d,k),0n),'literal central incidence');
          distinct.push(stars);
          const power=counts.reduce((s,d)=>s+BigInt(d)**BigInt(k),0n);
          let partition=0n;
          for(let j=0;j<=k;j++)partition+=stir[k][j]*fact(j)*distinct[j];
          assert(partition===power,'set-partition moment');
          c.rawMomentTests++;
          const K=BigInt(k), pairs=choose(k,2);
          assert(a**K*vol*mB<=b**K*(stars*mB+pairs*vol),'finite forcing');
          c.finitePowerTests++;
          if(k===1){assert(stars*b===a*vol,'one-leaf density');c.singleLeafEqualities++}
          const host=mB**K, good=fact(k)*choose(m,k), loss=host-good;
          // Every collision pattern retains a uniform first leaf. Other successes are bounded by it.
          assert(power*b*vol<=M*(good*stars*b+loss*a*vol),'sharp empirical collision bound');
          assert(a**K*host*vol*b<=b**K*(good*stars*b+loss*a*vol),'sharp finite forcing');
          c.sharpCollisionTests++;
          if((good*stars*b+loss*a*vol)*mB<(stars*mB+pairs*vol)*host*b)c.strictImprovements++;
        }
      }
    }
  }
  return c;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
