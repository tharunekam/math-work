import { pathToFileURL } from "node:url";

export function oddPowerful(lo=3,hi=434,reverse=false,leadingBound=true) {
  const primes=[];
  for(let n=3;n<=hi;n+=2){
    let ok=true;for(let p=3;p*p<=n;p+=2)if(n%p===0){ok=false;break;}
    if(ok)primes.push(n);
  }
  const D=x=>10n**BigInt(String(x).length);
  const result={lo,hi,reverse,terminal_cases:0,prefix_visits:0,full_comparisons:0,fixed:[]};
  for(const q of primes)for(let b=3;b<=13;b+=2){
    if(q<lo||(b>=5&&q>=57))continue;
    if(q===5&&b%5!==0)continue;
    const need5=b%5===0, list=primes.filter(p=>p<q&&(p!==5||need5));
    const Q=BigInt(q)**BigInt(b),V=D(q)*D(b),T=BigInt(String(q)+b);
    const ops=list.map(p=>Array.from({length:13},(_,k)=>{
      const e=k+2;return [BigInt(p)**BigInt(e),D(p)*D(e),BigInt(String(p)+e),e];}));
    const bound=(xs)=>{let n=1n,d=1n;for(const p of xs){
      const w=10n*D(p),pp=BigInt(p*p);if(w>pp){n*=w;d*=pp;}
    }return [n,d];};
    const available=Array.from({length:list.length+1},(_,j)=>bound(reverse?list.slice(0,j):list.slice(j)));
    if(reverse&&leadingBound){
      // Among possible earlier subsets, keep their first (leading) block
      // separate. Its code plus one is much smaller than its decimal width.
      // The empty earlier subset has ratio one.
      for(let j=0;j<=list.length;j++){
        let bestN=1n,bestD=1n;
        for(let k=0;k<j;k++){
          const [tn,td]=bound(list.slice(k+1,j));
          for(const [pw,w,block]of ops[k]){
            const n=(block+1n)*tn,d=pw*td;
            if(n*bestD>bestN*d){bestN=n;bestD=d;}
          }
        }
        available[j]=[bestN,bestD];
      }
    }
    result.terminal_cases++;
    if(!reverse){
      function visit(i,F,C,has5){
        const [n,d]=available[i];if((C+1n)*n*V<=F*d*Q)return;
        result.prefix_visits++;
        if(has5===need5){result.full_comparisons++;if(F*Q===C*V+T)result.fixed.push(String(F*Q));}
        for(let j=i;j<list.length;j++){
          if(need5&&!has5&&list[j]>5)break;
          for(const [pw,w,block]of ops[j])visit(j+1,F*pw,C*w+block,has5||list[j]===5);
        }
      }
      visit(0,1n,0n,q===5);
    }else{
      function visit(j,F,W,C,has5){
        const [n,d]=available[j];if(n*W<=d*F)return;
        result.prefix_visits++;
        if(has5===need5){result.full_comparisons++;if(F===C)result.fixed.push(String(F));}
        for(let k=0;k<j;k++){
          if(need5&&!has5&&list[k]<5)continue;
          for(const [pw,w,block]of ops[k])visit(k,F*pw,W*w,block*W+C,has5||list[k]===5);
        }
      }
      visit(list.length,Q,V,T,q===5);
    }
  }
  return result;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const reverse=process.argv.includes('--reverse');
  const ranges=[[3,59],[60,119],[120,219],[220,319],[320,434]];
  const rows=ranges.map(([lo,hi])=>oddPowerful(lo,hi,reverse,!process.argv.includes('--plain-bound')));
  if(rows.some(row=>row.fixed.length!==0))throw Error('fixed point found');
  console.log(JSON.stringify(rows,null,2));
}
