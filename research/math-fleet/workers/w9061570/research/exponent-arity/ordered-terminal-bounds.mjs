function orderedTerminalBounds() {
  const digits=n=>String(n).length, place=n=>10**digits(n),prime=[];
  for(let n=2;n<20000;n++)if(prime.every(p=>n%p!==0))prime.push(n);
  const scale=1000,lo=new Map(prime.map(p=>[p,(BigInt(p)**1000n).toString().length-1]));
  const numerators=[["half",1,2],["two_thirds",2,3],["three_quarters",3,4],["gap_three",0,0]];
  const stats=Object.fromEntries(numerators.map(([key])=>[key,{last_possible_arity:0,last_possible_terminal:0,possible_pairs:0,exact_boundary_comparisons:0,rows_examined:0}]));
  for(let i=19;i<prime.length;i++){
    const q=prime[i],best=prime.slice(0,i).sort((a,b)=>place(b)*a-place(a)*b);
    let sum=0,compressed=0,known=0,product=1n;
    for(let k=2;k<=i+1;k++){
      if(k>2){let p=best[k-3];sum+=digits(p);compressed+=lo.get(p);}
      if(k<20)continue;
      for(const [key,num,den] of numerators){
        const st=stats[key],h=den?Math.floor(k*num/den):k-3;
        st.rows_examined++;
        const logL=lo.get(2)+(h+1)*lo.get(q)+compressed;
        const exponent=k+digits(q)+digits(h+1)-1+sum;
        const logU=lo.get(3)+scale*exponent;
        if(logL>=logU+1)continue;
        if(logL+h+k>logU){
          while(known<k-2){product*=BigInt(best[known]);known++;}
          st.exact_boundary_comparisons++;
          if(2n*(BigInt(q)**BigInt(h+1))*product>=3n*(10n**BigInt(exponent)))continue;
        }
        st.possible_pairs++;
        if(k>st.last_possible_arity||k===st.last_possible_arity&&q>st.last_possible_terminal){
          st.last_possible_arity=k;st.last_possible_terminal=q;
        }
      }
    }
  }
  return {prime_limit:20000,prime_count:prime.length,scale,stats};
}
function certifyOrderedCutoffs() {
  const primes=[];
  for(let p=2;p<20000;p++){
    let yes=true;for(let d=2;d*d<=p;d++)if(p%d===0){yes=false;break;}
    if(yes)primes.push(p);
  }
  const width=p=>10**String(p).length;
  const laws=[["half",312,1,2,0],["two_thirds",62,2,3,0],["three_quarters",42,3,4,0],["gap_three",20,1,1,-3]];
  const result=Object.fromEntries(laws.map(([name,from])=>[name,{from,covered:0,peaks:0}]));
  for(let t=19;t<primes.length;t++){
    const q=primes[t],qb=BigInt(q),bank=primes.slice(0,t).sort((x,y)=>width(y)*x-width(x)*y),demands=[];
    for(const [name,from,a,b,shift] of laws){
      const top=t+1;if(from>top)continue;
      const h=k=>Math.floor(k*a/b)+shift;
      function rising(k){let n=10n**BigInt(b),d=qb**BigInt(a);
        for(let j=k-2;j<k+b-2;j++){n*=BigInt(width(bank[j]));d*=BigInt(bank[j]);}
        return n>=d;
      }
      const z=result[name];z.covered+=top-from+1;
      for(let offset=0;offset<b;offset++){
        let start=from+offset;
        while(start<=top){
          const firstWidth=width(h(start)+1);
          let end=start;
          while(end+b<=top&&width(h(end+b)+1)===firstWidth)end+=b;
          let lo=0,hi=(end-start)/b;
          while(lo<hi){const mid=Math.floor((lo+hi)/2);if(rising(start+mid*b))lo=mid+1;else hi=mid;}
          const k=start+lo*b;demands.push([k,name,h(k)]);
          z.peaks++;start=end+b;
        }
      }
    }
    demands.sort((x,y)=>x[0]-y[0]);
    let used=0,prod=1n,digits=0;
    for(const [k,name,h] of demands){
      while(used<k-2){const p=bank[used++];prod*=BigInt(p);digits+=String(p).length;}
      const left=2n*qb**BigInt(h+1)*prod;
      const right=3n*10n**BigInt(k+String(q).length+String(h+1).length-1+digits);
      if(left<right)throw Error("retained feasible pair at cut "+[name,k,q]);
    }
  }
  return result;
}
import {readFileSync} from "node:fs";
const original=orderedTerminalBounds(), independent=certifyOrderedCutoffs();
const old=JSON.parse(readFileSync(new URL("./ordered-terminal-receipt.json",import.meta.url),"utf8"));
if(JSON.stringify(old)!==JSON.stringify({bounds:original,independent}))throw Error("census receipt mismatch");
const required={half:312,two_thirds:62,three_quarters:42,gap_three:20};
for(const [law,min] of Object.entries(required)){
  if(original.stats[law].last_possible_arity>=min||independent[law].from!==min||independent[law].covered<=0)throw Error("failed cutoff "+law);
}
console.log(JSON.stringify({required,independent}));
