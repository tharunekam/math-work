function independentReplay() {
  const mod = (a,p)=>((a%p)+p)%p;
  function inv(a,p){let r=p,s=mod(a,p),x=0,y=1;while(s){const q=Math.floor(r/s);[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}if(r!==1)throw Error("nonunit");return mod(x,p)}
  function assert(v,s){if(!v)throw Error(s)}
  function isprime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
  const fc=new Map();
  function factor(p){if(fc.has(p))return fc.get(p);for(let x=1;x*x<p;x+=2){const y=Math.floor(Math.sqrt(p-x*x));if(y>0&&y%2===0&&x*x+y*y===p){fc.set(p,[x,y]);return [x,y]}}throw Error("no factor "+p)}
  function splitBlock(lo,count=Infinity){const out=[];for(let p=lo;p<=2*lo;p++)if(p%4===1&&isprime(p)){out.push(p);if(out.length===count)break}return out}
  function root(p,s){const [x,y]=factor(p);return mod(-x*inv(s*y,p),p)}
  function ratio(r,s,p,I){const [x,y]=factor(r);return mod((x-I*s*y)*inv(x+I*s*y,p),p)}
  let entries=0,pairChecks=0;
  for(const lo of [10,25,50,100,250,500,1000,3000]){
    const ps=splitBlock(lo);
    for(const p of ps)for(const eps of [-1,1]){
      const I=root(p,eps), vals=[];
      for(const r of ps)if(r!==p)for(const s of [-1,1])vals.push([r,s,ratio(r,s,p,I)]);
      const seen=new Set(vals.map(v=>v[2]));assert(!seen.has(1)&&seen.size===vals.length,"ratio injection");
      entries+=vals.length;
      for(let i=0;i<vals.length;i++)for(let j=i+1;j<vals.length;j++){
        const [r,s,R]=vals[i],[t,u,T]=vals[j];
        const [a,b]=factor(r),[c,d]=factor(t), det=a*u*d-s*b*c;
        assert(det%2===0&&Math.abs(det)<2*p&&det%p!==0&&R!==T,"even determinant");pairChecks++;
      }
    }
  }
  const p=101,I=root(p,1),three=[[109,-1],[157,1],[173,1]].map(([r,s])=>ratio(r,s,p,I));
  assert(three.reduce((a,b)=>a*b%p,1)===1&&three.every(x=>x!==1),"three-switch witness");
  assert(ratio(13,1,5,root(5,1))===ratio(17,1,5,root(5,1)),"noncomparable witness");
  const gcd=(a,b)=>{while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a};
  const ngcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b;
  const comb=(n,k,start=0)=>k===0?[[]]:Array.from({length:n-start-k+1},(_,i)=>start+i).flatMap(i=>comb(n,k-1,i+1).map(c=>[i,...c]));
  const tuples=(sizes)=>sizes.length===0?[[]]:Array.from({length:sizes[0]},(_,i)=>tuples(sizes.slice(1)).map(x=>[i,...x])).flat();
  const results=[];
  const scopes=[[3,[3,4],[1,1],"full"],[5,[5,5],[1,1],"full"],[3,[5,5,5],[1,1,1],"full"],[4,[3,4,5],[1,1,1],"full"],[3,[4,4],[2,2],"full"],[5,[5,5,5],[1,1,1],"sync"],[5,[4,4,4],[1,1,1],"sum"]];
  for(const [h,ts,fs,mode] of scopes){
    const blocks=ts.map((t,j)=>splitBlock([500,10000,200000][j],h*t));
    const all=blocks.flat(), jOf=new Map(blocks.flatMap((ps,j)=>ps.map(p=>[p,j])));
    const l=ts.reduce((a,b)=>a*b/ngcd(a,b),1),weights=ts.map(t=>l/t),W=l*ts.length;
    const opts=ts.map((t,j)=>comb(t,fs[j]));
    const idxs=tuples(opts.map(o=>o.length)).filter(v=>mode==="sync"?v.every((x,j)=>x===v[0]%opts[j].length):mode==="sum"?v.reduce((a,b)=>a+b,0)%2===0:true);
    const raw=[0,1].map(color=>Array.from({length:h},(_,g)=>idxs.map(idx=>{
      const ori=new Map();
      for(let j=0;j<ts.length;j++)for(let k=0;k<ts[j];k++){
        const p=blocks[j][g*ts[j]+k],s=(color===0?1:-1)*(opts[j][idx[j]].includes(k)?-1:1);
        ori.set(p,s);
      }
      // Independent coordinates: directly multiply every unomitted rational prime and every omitted conjugate factor.
      let z=[1n,0n], D=[1n,0n];
      for(const p of all){
        if(!ori.has(p)){z=mul(z,[BigInt(p),0n]);continue}
        const [x,y]=factor(p),s=ori.get(p);
        z=mul(z,[BigInt(x),BigInt(-s*y)]);
        D=mul(D,[BigInt(x),BigInt(s*y)]);
      }
      // Both residue roots for every allocated p, computed from the denominator product.
      const residues=new Map();
      for(const p of all){const pp=BigInt(p);residues.set(p,[-1,1].map(s=>mod(Number(D[0]%pp)+root(p,s)*Number(D[1]%pp),p)))}
      return {g,ori,z,D,residues};
    })).flat());
    for(const u of [1,3,7]){
      const A=raw[0].map(a=>({...a,z:a.z.map(x=>x*BigInt(u))})),B=raw[1].map(b=>({...b,z:[-b.z[1],b.z[0]]}));
      const n=A.length, palette=new Set();assert(n===B.length&&new Set([...A,...B].map(x=>x.z.join(","))).size===2*n,"disjoint");
      let G=0n,O=0,H=0,C=0,bad=0,checks=0,erasures=0,maxpin=0,pinned_energy=0;
      for(const a of A){
        const seen=new Map(), low=new Map();
        for(const b of B){
          const L=norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);assert(L>0n,"positive label");palette.add(L);G=gcd(G,L);seen.set(L,(seen.get(L)||0)+1);
          let e=0;
          const union=new Set([...a.ori.keys(),...b.ori.keys()]);
          for(const p of union){
            const w=weights[jOf.get(p)],pp=BigInt(p),as=a.ori.get(p),bs=b.ori.get(p);
            if(as!==undefined&&bs!==undefined){
              O+=w;const same=as===bs;if(same){H+=w;e+=w}assert((L%pp===0n)===same,"shared orientation");
            }else if(bs!==undefined){
              // beta is the conjugate of the E factor: denominator residue index is root(p,-bs).
              const idx=-bs===-1?0:1, i=root(p,-bs), ar=a.residues.get(p)[idx],br=b.residues.get(p)[idx];
              assert(ar!==0&&br!==0,"outside denominator units");
              const erase=mod(ar+i*u*br,p)===0;
              assert(L%pp===0n&&((L%(pp*pp)===0n)===erase),"actual cancellation equivalence");
              if(erase){C+=w;e+=w;erasures++}
            }else assert(L%pp===0n,"A-only factor");
            checks++;
          }
          if(low.has(L)){const [ee,gg]=low.get(L);assert(ee===e&&(e>=W||gg===b.g),"support decoder")}else low.set(L,[e,b.g]);
          if(e>=W)bad++;
        }
        for(const v of seen.values()){maxpin=Math.max(maxpin,v);pinned_energy+=v*v}
      }
      assert(all.every(p=>G%BigInt(p)!==0n),"primitive at allocated primes");
      assert(2*palette.size*n>=n*n-bad&&bad*W<=H+C,"actual pinned bound");
      if(mode==="full"){const den=Math.min(...ts.map((t,j)=>Math.max(fs[j],t-fs[j])+1));assert(C*den<=n*n*W-O,"shadow bound")}
      results.push({h,ts,fs,mode,u,n,K:palette.size,gcd:String(G),O,H,C,bad,weight:W,checks,erasures,maxpin,pinned_energy,pairs:n*n});
    }
  }
  return {local:{both_roots_ratio_entries:entries,both_roots_distinct_pair_checks:pairChecks,three_flip_ratios:three},scopes:results};
}
console.log(JSON.stringify(independentReplay(),null,2));
