"use strict";
function replay(){
  const check=(x,m)=>{if(!x)throw Error(m)};
  const out={schema:1,hash_walk_checks:0,hash_literal_checks:0,mark_pattern_checks:0,graphs:{},repair_checks:0,disjoint_pairs:0,unpriced_combinations:0,priced_combinations:0,strict_vacancy_superadditivity:0,positive_pair_gains:0,addition_only_vacancy_failures:0,unmasked_full_failures:0};
  for(let r=1;r<=16;r++){
    let a=Array(r+1).fill(0n);a[0]=1n;let den=1n,old=null;
    for(let d=1;d<=31;d++){
      let b=Array(r+1).fill(0n);
      for(let j=0;j<=r;j++){if(j>0)b[j-1]+=BigInt(j)*a[j];if(j<r)b[j+1]+=BigInt(r-j)*a[j]}
      a=b;den*=BigInt(r);
      check(a.reduce((s,x)=>s+x,0n)===den,"walk mass");
      check(a.every((x,j)=>j%2===d%2||x===0n),"walk parity");
      if(d===3)check(a[1]*BigInt(r*r)===den*BigInt(3*r-2),"three-step formula");
      if(d%2===1){if(old)check(a[1]*old[1]<=old[0]*den,"odd walk monotonicity");old=[a[1],den];if(d>=3)check(a[1]*BigInt(r)<=3n*den,"collision bound")}
      out.hash_walk_checks++;
    }
  }
  for(let r=2;r<=5;r++)for(let d=1;d<=7;d++){
    const a=Array(r+1).fill(0),pop=x=>{let z=0;for(;x;x=(x&(x-1))>>>0)z++;return z};
    function walk(i,x){if(i===d){a[pop(x)]++;return}for(let j=0;j<r;j++)walk(i+1,x^(1<<j))}
    walk(0,0);let b=Array(r+1).fill(0);b[0]=1;
    for(let t=0;t<d;t++){let c=Array(r+1).fill(0);for(let j=0;j<=r;j++){if(j)c[j-1]+=j*b[j];if(j<r)c[j+1]+=(r-j)*b[j]}b=c}
    check(a.every((x,j)=>x===b[j]),"literal hash walk");out.hash_literal_checks++;
  }
  const pop=x=>{let z=0;for(x>>>=0;x;x=(x&(x-1))>>>0)z++;return z};
  for(let r=1;r<=3;r++){
    const N=1<<r,lim=1<<N,nb=Array.from({length:N},(_,i)=>{let b=0;for(let j=0;j<r;j++)b|=1<<(i^(1<<j));return b});
    const masks=Array.from({length:lim},(_,m)=>{let s=0;for(let i=0;i<N;i++)if((m&(1<<i))&&!(m&nb[i]))s|=1<<i;return s});
    for(let s=0;s<lim;s++){
      let ns=0;for(let i=0;i<N;i++)if(s&(1<<i))ns|=nb[i];
      if(s&ns)continue;
      const count=masks.filter(m=>(m&s)===s).length;
      check(count===2**(N-pop(s)-pop(ns)),"exact marked independent-set formula");
      out.mark_pattern_checks++;
    }
  }
  let seed=0x7c31e2a9;const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
  for(let n=2;n<=4;n++){
    const N=1<<n,edges=[],index=new Map(),faces=[],opp=[];
    for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i))){index.set(i*N+x,edges.length);edges.push([x,x^(1<<i)])}
    const E=edges.length,bit=i=>(1<<i)>>>0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){
      const a=index.get(i*N+x),b=index.get(i*N+(x^(1<<j))),c=index.get(j*N+x),d=index.get(j*N+(x^(1<<i)));
      faces.push((bit(a)|bit(b)|bit(c)|bit(d))>>>0);opp.push((bit(a)|bit(b))>>>0,(bit(c)|bit(d))>>>0);
    }
    const stats=g=>{let v=0;for(const f of faces){const q=(g&f)>>>0;if(q===f)return -1;if(!q)v++}return v};
    const oppFree=g=>opp.every(f=>((g&f)>>>0)!==f);
    const gs=[];
    if(n<=3){for(let g=0;g<2**E;g++)if(stats(g)>=0)gs.push(g)}
    else {for(let q=0;q<24;q++){let order=Array.from({length:E},(_,i)=>i);for(let j=E-1;j>0;j--){const k=rand()%(j+1);[order[j],order[k]]=[order[k],order[j]]}let g=0;for(const i of order){if(rand()%5===0)continue;let h=(g|bit(i))>>>0;if(stats(h)>=0)g=h}gs.push(g)}}
    out.graphs[n]=gs.length;
    const diff=[];
    function make(start,m,vs,k){if(k>0)diff.push({m:m>>>0,vs});if(k===(n===4?2:3))return;for(let i=start;i<E;i++){let [u,v]=edges[i];make(i+1,(m|bit(i))>>>0,vs|(1<<u)|(1<<v),k+1)}}
    make(0,0,0,0);
    const pairs=[];for(let a=0;a<diff.length;a++)for(let b=a+1;b<diff.length;b++)if(!(diff[a].vs&diff[b].vs))pairs.push([a,b]);
    const cache=n<=3?Array.from({length:2**E},(_,g)=>stats(g)):null;
    const vstat=g=>cache?cache[g]:stats(g);
    for(const g of gs){
      const v0=vstat(g),e0=pop(g);
      const rr=diff.map(({m})=>{const h=(g^m)>>>0,v=vstat(h);if(v<0)return null;out.repair_checks++;return {m,add:(m&~g)>>>0,del:(m&g)>>>0,v,e:pop(h)-e0}});
      for(const [a,b] of pairs){
        const A=rr[a],B=rr[b];if(!A||!B)continue;
        out.disjoint_pairs++;
        const h=(g^A.m^B.m)>>>0,v=vstat(h),add=(A.add|B.add)>>>0,del=(A.del|B.del)>>>0;
        if(!oppFree(add)){if(v<0)out.unmasked_full_failures++;continue}
        check(v>=0,"combined square-free");
        check(pop(h)-e0===A.e+B.e,"edge gain additivity");
        out.unpriced_combinations++;
        if(!oppFree(del)){if(v>A.v+B.v-v0)out.addition_only_vacancy_failures++;continue}
        check(v<=A.v+B.v-v0,"vacancy superadditivity");
        out.priced_combinations++;
        if(v<A.v+B.v-v0)out.strict_vacancy_superadditivity++;
        if(A.e>0&&B.e>0)out.positive_pair_gains++;
      }
    }
  }
  return out;
}
console.log(JSON.stringify(replay()));
