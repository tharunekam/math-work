function census(x,U,Hmax,kmax) {
  const all=[2,3,5,7,11,13,17,19],p=all.filter(q=>q<=x),P=p.reduce((a,q)=>a*q,1);
  const unit=new Uint8Array(P).fill(1);
  for(const q of p)for(let n=0;n<P;n+=q)unit[n]=0;
  const Q=all.filter(q=>q<=U).reduce((a,q)=>a*q,1),B=Hmax+1,keys=B**kmax;
  const tbl=new Int8Array(Q*keys).fill(-1);
  const after=[];
  for(let n=P;n<P*2 && after.length<=kmax;n++)if(unit[n%P])after.push(n);
  for(let t=P-1;t>=0;t--){
    const idx=(t%Q)*keys;
    let code=0;
    for(let k=0;k<=kmax;k++){
      const pos=after[k]-t, height=Math.min(Hmax,pos-1);
      tbl[idx+code]=Math.max(tbl[idx+code],height);
      if(pos>Hmax)break;
      code=code*B+pos;
    }
    if(unit[t]){after.unshift(t);after.pop();}
  }
  const out=[];
  for(const u of [2,3,5,7].filter(z=>z<=U)){
    const old=all.filter(q=>q<=u),mod=old.reduce((a,q)=>a*q,1), heights=new Int8Array(mod*keys).fill(-1);
    for(let a=0;a<Q;a++)for(let code=0;code<keys;code++)
      heights[(a%mod)*keys+code]=Math.max(heights[(a%mod)*keys+code],tbl[a*keys+code]);
    for(let k=0;k<=Math.min(kmax,u);k++){
      let failure=null, patternsChecked=0;
      for(let H=0;H<=Hmax&&!failure;H++)for(let a=0;a<mod&&!failure;a++){
        const candidates=[];for(let n=1;n<=H;n++)if(old.every(q=>(a+n)%q))candidates.push(n);
        function enumerate(start,D,code){
          ++patternsChecked;
          if(heights[a*keys+code]<H){failure={H,a,D:[...D]};return;}
          if(D.length===k)return;
          for(let i=start;i<candidates.length&&!failure;i++){
            D.push(candidates[i]);enumerate(i+1,D,code*B+candidates[i]);D.pop();
          }
        }
        enumerate(0,[],0);
      }
      // Verify every first missing pattern directly on residues of the remaining primes.
      // This recursion is independent of traversal of the periodic wheel.
      let direct=null;
      if(failure){
        const {H,a,D}=failure,sites=[];
        for(let n=1;n<=H;n++)if(old.every(q=>(a+n)%q)&&!D.includes(n))sites.push(n);
        const fresh=p.filter(q=>q>u), masks=fresh.map(q=>{
          const allowed=[];
          for(let h=0;h<q;h++)if(D.every(n=>n%q!==h)){
            let m=0n;sites.forEach((n,i)=>{if(n%q===h)m|=1n<<BigInt(i);});allowed.push(m);
          }
          return [...new Set(allowed)].sort((a,b)=> (a<b)?1:-1);
        });
        const memo=new Map();
        function cover(i,left){
          if(!left)return true;
          if(i>=masks.length)return false;
          const key=i+","+left;if(memo.has(key))return memo.get(key);
          const yes=masks[i].some(m=>cover(i+1,left&~m));memo.set(key,yes);return yes;
        }
        direct=cover(0,(1n<<BigInt(sites.length))-1n);
        if(direct)throw Error("wheel failure contradicts direct assignment");
      }
      out.push({x,u,k,uniformHeight:failure?failure.H-1:null,checkedThrough:Hmax,patternsChecked,failure,directFailureFeasible:direct});
    }
  }
  return {x,P,maximumOldCutoff:U,maximumHeight:Hmax,maximumHoles:kmax,rows:out};
}
function report(){return [11,13,17,19].map(x=>census(x,7,32,3));}
console.log(JSON.stringify(report(),null,2));

