'use strict';
// Exact finite replay of the facet-deficit and robust matching identities.
function replay(){
  const maxima=[0,1,3,9,24,56];
  const pc=x=>{let a=0;while(x){x&=x-1;a++}return a};
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  const edges=n=>Array.from({length:n},(_,i)=>Array.from({length:1<<n},(_,x)=>[x,i]).filter(([x])=>!(x&(1<<i)))).flat();
  const key=(x,i,n)=>i*(1<<n)+x;
  const eSet=(n,h)=>new Set(edges(n).filter((e,j)=>Boolean((h>>BigInt(j))&1n)).map(([x,i])=>key(x,i,n)));
  const present=(E,n,x,i)=>E.has(key(x&~(1<<i),i,n));
  const squareFree=(n,E)=>{
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<(1<<n);x++)if(!(x&((1<<i)|(1<<j)))){
      if(present(E,n,x,i)&&present(E,n,x^(1<<j),i)&&present(E,n,x,j)&&present(E,n,x^(1<<i),j))return false
    }
    return true
  };
  const facets=(n,S)=>Array.from({length:1<<n},(_,y)=>y).filter(y=>(y&~S)===0);
  const cnt=(n,E,S,y)=>edges(n).filter(([x,i])=>!(S&(1<<i))&&(x&S)===y&&present(E,n,x,i)).length;
  const direction=(n,E,S,y,i)=>edges(n).filter(([x,j])=>i===j&&(x&S)===y&&present(E,n,x,i)).length;
  const matching=(n,sites,L,C)=>{
    const adj=new Map(sites.map(x=>[x,[]]));
    for(let [x,y] of L){if(pc(x)%2)[x,y]=[y,x];adj.get(x).push(y)}
    const partner=new Map();
    const augment=(x,seen)=>{
      for(const y of adj.get(x)){if(seen.has(y))continue;seen.add(y);
        if(!partner.has(y)||augment(partner.get(y),seen)){partner.set(y,x);return true}
      }return false
    };
    for(const x of sites)if(pc(x)%2===0)augment(x,new Set());
    const matched=[...partner].map(([y,x])=>[x,y]);
    check(new Set(matched.flat()).size===2*matched.length,"matching not disjoint");
    const cross=matched.filter(([x,y])=>C.has(x)!==C.has(y));
    check(matched.every(([x,y])=>C.has(x)||C.has(y)),"cover not a cover");
    return {nu:matched.length,cross:cross.length};
  };
  const alpha=(sites,L)=>{
    const loc=new Map(sites.map((x,i)=>[x,i]));
    const forbidden=L.map(([x,y])=>(1<<loc.get(x))|(1<<loc.get(y)));
    let best=0;
    for(let t=0;t<(1<<sites.length);t++)if(pc(t)>best&&forbidden.every(f=>(f&t)!==f))best=pc(t);
    return best
  };
  const summary={};
  function audit(n,graphs){
    const out={graphs:graphs.length,facet_assignments:0,conditional_direction_identities:0,matching_checks:0,zero_deficit_restricted_matching_checks:0,largest_deficit:0,largest_gain:0,largest_cross_matching_shortfall:0};
    const N=1<<n, all=(1<<n)-1;
    for(const E of graphs){
      check(squareFree(n,E),"not square free");
      const delta=maxima[n]-E.size;
      check(delta>=0,"maximum exceeded");
      const p=Array.from({length:n},(_,i)=>direction(n,E,0,0,i));
      check(p.reduce((a,b)=>a+b,0)===E.size,"direction total");
      for(let S=0;S<all;S++){
        const s=pc(S),m=n-s;
        const ys=facets(n,S);
        const defs=ys.map(y=>maxima[m]-cnt(n,E,S,y));
        check(defs.every(d=>d>=0),"facet maximum exceeded");
        const D=defs.reduce((a,b)=>a+b,0);
        const crossTotal=p.reduce((a,b,i)=>a+((S>>i&1)?b:0),0);
        check(D===(1<<s)*maxima[m]-maxima[n]+delta+crossTotal,"facet-deficit identity");
        out.facet_assignments+=ys.length;
        out.largest_deficit=Math.max(out.largest_deficit,D);
        for(let i=0;i<n;i++)if(!(S&(1<<i))){
          let sumGain=0,sumShort=0;
          for(let h=0;h<ys.length;h++){
            const y=ys[h],d=defs[h];
            const child=S|(1<<i);
            const child0=maxima[m-1]-cnt(n,E,child,y);
            const child1=maxima[m-1]-cnt(n,E,child,y|(1<<i));
            const cross=direction(n,E,S,y,i);
            check(cross===maxima[m]-2*maxima[m-1]+child0+child1-d,"child directional identity");
            check(cross>=maxima[m]-2*maxima[m-1]-d,"conditional lower bound");
            out.conditional_direction_identities++;
            const sites=Array.from({length:N},(_,x)=>x).filter(x=>(x&S)===y&&!(x&(1<<i)));
            const C=new Set(sites.filter(x=>!present(E,n,x,i)));
            const L=[];
            for(const x of sites)for(let j=0;j<n;j++)if(j!==i&&!(S&(1<<j))&&!(x&(1<<j))&&present(E,n,x,j)&&present(E,n,x^(1<<i),j))L.push([x,x^(1<<j)]);
            const {nu,cross:crossMatch}=matching(n,sites,L,C);
            check(alpha(sites,L)===sites.length-nu,"König independent replay");
            const gain=C.size-nu;
            check(0<=gain&&gain<=d,"local gain exceeds facet deficit");
            const short=C.size-crossMatch;
            check(short>=0&&short<=2*gain,"matching shortfall");
            sumGain+=gain;sumShort+=short;
            out.matching_checks++;
            out.largest_gain=Math.max(out.largest_gain,gain);
            out.largest_cross_matching_shortfall=Math.max(out.largest_cross_matching_shortfall,short)
          }
          check(sumGain<=D&&sumShort<=2*D,"aggregate robust matching bound");
          if(D===0){check(sumShort===0,"zero deficit must saturate");out.zero_deficit_restricted_matching_checks++}
        }
      }
    }
    summary["Q"+n]=out
  }
  const q3=[];
  for(let h=0n;h<4096n;h++){const E=eSet(3,h);if(squareFree(3,E))q3.push(E)}
  check(q3.length===2902,"Q3 catalogue");
  audit(3,q3);
  const q4=[];
  const q3max=q3.filter(E=>E.size===9);
  check(q3max.length===8,"Q3 optimum catalogue");
  for(const A of q3max)for(const B of q3max)for(let t=0;t<256;t++)if(pc(t)===6){
    const E=new Set();
    for(const [x,i] of edges(3)){if(present(A,3,x,i))E.add(key(x,i,4));if(present(B,3,x,i))E.add(key(x|8,i,4))}
    for(let x=0;x<8;x++)if(t>>x&1)E.add(key(x,3,4));
    if(squareFree(4,E))q4.push(E)
  }
  check(q4.length===8,"Q4 optimum catalogue");
  audit(4,q4);
  const q5=["0x35afdbbee77ddbe47ebc","0x35afdbbee77ddbe47ebd","0xb6df79ef7a97e95cbff4"].map(h=>eSet(5,BigInt(h)));
  check(q5.map(E=>E.size).join(",")==="55,56,55","Q5 witnesses");
  audit(5,q5);
  return summary
}
console.log(JSON.stringify(replay(),null,2));
