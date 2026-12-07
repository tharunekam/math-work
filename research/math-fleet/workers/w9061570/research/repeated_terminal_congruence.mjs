export function repeatedTerminalCongruence(limit, chunkSize, emit) {
  if(!Number.isSafeInteger(limit)||limit<1||limit>100000000||!Number.isSafeInteger(chunkSize)||chunkSize<1)throw Error("invalid size");
  const spf=new Uint16Array(Math.floor(limit/2)+1);
  for(let p=3;p*p<=limit;p+=2){if(spf[p>>1])continue;for(let j=p*p;j<=limit;j+=2*p)if(!spf[j>>1])spf[j>>1]=p;}
  const D=n=>10n**BigInt(n.toString().length),gcd=(a,b)=>{while(b){[a,b]=[b,a%b];}return a;};
  function inv(a,m){let t=0n,u=1n,r=m,s=a;
    while(s){const k=r/s;[t,u]=[u,t-k*u];[r,s]=[s,r-k*s];}
    if(r!==1n)throw Error("inverse of nonunit");return (t%m+m)%m;
  }
  for(let start=1;start<=limit;start+=chunkSize){
    let end=Math.min(limit,start+chunkSize-1);
    let record={low:start,high:end,inspected:end-start+1,viable_exponent_pairs:0,congruence_compatible_pairs:0,actual_progression_terms:0,integer_crossings:[]};
    for(let f=start;f<=end;f++){
      let v=f,c=0n,last=1;
      while(v>1){const p=v%2===0?2:(spf[v>>1]||v);let e=0;
        do {v/=p;e++;}while(v%p===0);
        c=BigInt(c.toString()+String(p)+String(e));last=p;
      }
      const F=BigInt(f),min=BigInt(last+1),B=100n*c+11n;
      for(let e=3n;F*min**(e-1n)<=B*e;e++){
        if((f%2===0&&e%2n!==0n)||(f%5===0&&e%5n!==0n))continue;
        record.viable_exponent_pairs++;
        const w=D(e),g=gcd(w,F);if(e%g!==0n)continue;
        const M=F/g,wi=M===1n?0n:inv(w/g,M),bound=B*e/F;
        record.congruence_compatible_pairs++;
        for(let width=10n;(width/10n)**(e-1n)<=bound;width*=10n){
          const lo=width/10n>min?width/10n:min;if(lo>=width)continue;
          const T=c*w*width+e;
          const residue=M===1n?0n:(M-(T/g*wi)%M)%M;
          let q=lo+(residue+M-lo%M)%M;
          for(;q<width&&q**(e-1n)<=bound;q+=M){
            record.actual_progression_terms++;
            if(F*q**e===T+w*q)record.integer_crossings.push({F:f,C:String(c),q:String(q),exponent:Number(e)});
          }
        }
      }
    }
    emit(record);
  }
}
