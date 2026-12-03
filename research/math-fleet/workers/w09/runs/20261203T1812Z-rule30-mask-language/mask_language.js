"use strict";
// Run: node mask_language.js > receipt.json
function run(){
  const Rn=677n,Rd=500n,Xn=37n,Xd=50n,STOP=65540,M=27;
  const le=(a,b,c,d)=>a*d<=b*c;
  const pow=(a,n)=>a**BigInt(n);
  // Exact integer checks of all base cases used in the written induction.
  for(let L=1;L<=3;L++){
    const l=BigInt(L),p=pow(Rn,L+1),q=pow(Rd,L+1);
    if(!le(Xd+l*Xn,Xd,p,q)||!le(Xd+(l-1n)*Xn,Xn,p,q))throw Error("one-black bound");
    if(!le(l+1n,1n,p*Rn,q*Rd)||!le(l*Xd,Xn,p*Rn,q*Rd))throw Error("long-black bound");
  }
  for(let L=0;L<=3;L++){
    const l=BigInt(L),p=pow(Rn,L),q=pow(Rd,L);
    if(!le(l+1n,1n,2n*p,q)||!le((L===0?1n:l)*Xd,Xn,2n*p,q))throw Error("tail bound");
  }
  if(4n*Rd>=3n*Rn)throw Error("induction ratio");
  // u,a,b count distinct masks having terminal possible-state sets {0,1},{0},{1}.
  function count(c,m){
    let u=1,a=0,b=0;
    for(let h=0;h<m;h++){
      if((c>>>h)&1){[u,a,b]=[u+a,b,0];}
      else{[u,a,b]=[u+a,0,u+b];}
    }
    return u+a+b;
  }
  let bruteCases=0;
  for(let m=0;m<=8;m++)for(let c=0;c<(1<<m);c++){
    let words=new Set();
    for(let a0=0;a0<2;a0++)for(let bs=0;bs<(1<<m);bs++){
      let a=a0,e=0;
      for(let h=0;h<m;h++){
        const ch=(c>>>h)&1;
        e|=((1-ch)*a)<<h;
        a=ch^(a|((bs>>>h)&1));
      }
      words.add(e);
    }
    if(words.size!==count(c,m))throw Error("brute mask language");
    bruteCases++;
  }
  // Exhaustive maximum across every center driver of each length <=20.
  const maxima=Array(21).fill(0);
  function dfs(m,u,a,b){
    maxima[m]=Math.max(maxima[m],u+a+b);
    if(m===20)return;
    dfs(m+1,u+a,0,u+b);
    dfs(m+1,u+a,b,0);
  }
  dfs(0,1,0,0);
  for(let m=0;m<=20;m++)if(!le(BigInt(maxima[m]),1n,2n*pow(Rn,m),pow(Rd,m)))throw Error("universal bound");
  // Exact actual-seed west and center words, both row orientations, scalar check.
  const bit=(x,j)=>j<0?0:Number((x>>BigInt(j))&1n),cap=(1n<<BigInt(M+1))-1n;
  let L=1n,R=1n,scalar=new Map([[0,1]]);
  const west=[],center=[],maskEast=[];
  for(let t=0;t<=STOP+M;t++){
    const k=t-M,wl=Number(((k>=0?L>>BigInt(k):L<<BigInt(-k)))&cap);
    let wr=0;
    for(let j=-M;j<=0;j++)wr|=bit(R,t-j)<<(j+M);
    const c=bit(L,t),east=bit(L,t+1);
    if(wl!==wr||c!==bit(R,t)||east!==bit(R,t-1))throw Error("orientation discrepancy");
    if(t<128){
      for(let j=-M;j<=1;j++)if(bit(L,t+j)!==(scalar.get(j)||0))throw Error("scalar discrepancy");
      const next=new Map();
      for(let j=-t-1;j<=t+1;j++){
        const q=(scalar.get(j-1)||0)^((scalar.get(j)||0)|(scalar.get(j+1)||0));
        if(q)next.set(j,q);
      }
      scalar=next;
    }
    west.push(wl);center.push(c);maskEast.push((1-c)*east);
    L=(L<<2n)^((L<<1n)|L);R=R^((R<<1n)|(R<<2n));
  }
  const actual=[];
  for(let m=1;m<=M;m++){
    const wset=new Set(),fibers=new Map(),emask=new Map();
    let cword=0,e=0;
    for(let h=0;h<=m;h++)cword|=center[h]<<h;
    for(let h=0;h<m;h++)e|=maskEast[h]<<h;
    for(let t=0;t<=STOP;t++){
      const w=west[t]>>>(M-m);
      wset.add(w);
      let f=fibers.get(cword);
      if(f===undefined){f=new Map();fibers.set(cword,f);}
      const old=f.get(e);
      if(old!==undefined&&old!==w)throw Error("fixed center/mask failed injectivity");
      f.set(e,w);
      if(t<STOP){cword=(cword>>>1)|(center[t+m+1]<<m);e=(e>>>1)|(maskEast[t+m]<<(m-1));}
    }
    let maxActual=0,maxFree=0,sumFree=0,strictFibers=0;
    for(const [c,f] of fibers){
      const n=count(c,m),nw=new Set(f.values()).size;
      if(nw!==f.size||f.size>n)throw Error("conditional fiber count");
      if(f.size<n)strictFibers++;
      maxActual=Math.max(maxActual,f.size);maxFree=Math.max(maxFree,n);sumFree+=n;
    }
    if(wset.size>sumFree)throw Error("west count bound");
    const denom=2n*pow(Rn,m),numer=BigInt(wset.size)*pow(Rd,m);
    const lower=Number((numer+denom-1n)/denom);
    if(lower>fibers.size)throw Error("derived center complexity bound");
    actual.push({m,distinct_west:wset.size,distinct_center:fibers.size,
      max_actual_masks_per_center:maxActual,max_free_masks_per_center:maxFree,
      strict_free_overestimates:strictFibers,sum_free_mask_counts:sumFree,
      lower_bound_center_words_from_uniform_bound:lower});
  }
  return {schema_version:1,scope:"finite exact tests of free-boundary language and finite actual-seed fibers; not Lean, not infinite seed growth",rational_rate:[677,500],potential:[1,[37,50]],base_cases_exact:true,brute_driver_cases:bruteCases,brute_through:8,exhaustive_driver_maxima_through_20:maxima,ages:[0,STOP],row_orientations_agree:true,scalar_crosscheck_through:127,actual};
}
console.log(JSON.stringify(run(),null,2));
