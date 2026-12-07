import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import core from "./inverse_period_relaxed.mjs";

export function revolutionShard(period, factors, start, end, core) {
  const rep=10n**BigInt(period)-1n;
  const pairs=Object.entries(factors).map(([p,e])=>[BigInt(p),e]);
  if(pairs.reduce((n,[p,e])=>n*p**BigInt(e),1n)!==rep)throw Error("factorization");
  const [left,right]=core.splitDivisors(pairs);
  if(start<0||end<start||end>left.length)throw Error("shard bounds");
  const lower=core.primeDivisors(period).map(p=>10n**BigInt(period/p)-1n);
  const ten=Array.from({length:period+1},(_,i)=>10n**BigInt(i));
  const small=[];for(let p=3;p<250;p+=2){
    if(p===5)continue;let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}
    if(ok)small.push(BigInt(p));
  }
  const output={period,start,end,total_outer:left.length,outer_width:right.length,exact_denominators:0,
    width_candidates:0,known_prefix_rejections:0,relaxed_encodings:[]};
  for(let i=start;i<end;i++)for(const rd of right){
    const d=left[i]*rd;if(d<100n||lower.some(v=>v%d===0n))continue;
    output.exact_denominators++;
    const T=rep/d,block=String(T).padStart(period,"0");
    const word=block+block.slice(0,5),F=d+10n;
    let known="";
    for(const p of small){if(F%p!==0n)continue;let m=F,e=0;while(m%p===0n){m/=p;e++;}
      known=String(p)+String(e);break;}
    const intervals=[];
    if(known){
      // If C begins with this actual prime-power block, and lies between
      // d/100 and d/10, only two possible decimal lengths remain.
      const digits=String(d).length,P=BigInt(known);
      for(const v of [digits-2,digits-1])if(v>=known.length){
        const x=ten[v-known.length];
        intervals.push([Number(P*x*100000n/d),Number((P+1n)*x*100000n/d)]);
      }
    }
    for(let j=block.indexOf("9");j!==-1;j=block.indexOf("9",j+1)){
      if(word.charCodeAt(j+1)===57)continue;
      output.width_candidates++;
      if(known){const v=99999-Number(word.slice(j,j+5));if(!intervals.some(([a,b])=>a<=v&&v<=b)){
        output.known_prefix_rejections++;continue;}}
      const C=d-ten[j]%d;
      if(10n*C>=d||100n*C<d)throw Error("rotated width classification");
      if(known&&!String(C).startsWith(known)){output.known_prefix_rejections++;continue;}
      const match=core.parseRelaxation(F,C);
      if(match!==null){
        let L=(period-j-1)%period;if(L===0)L=period;
        if((10n*C*core.modPow(10n,BigInt(L),d)+1n)%d)throw Error("rotated integral quotient");
        output.relaxed_encodings.push([String(F),String(C),L,period,match]);
      }
    }
  }
  return output;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [period, start, end] = process.argv.slice(2).map(Number);
  if (![period, start, end].every(Number.isInteger)) {
    throw Error("usage: node inverse_period_rotation.mjs PERIOD OUTER_START OUTER_END");
  }
  const packet = JSON.parse(readFileSync(new URL("./inverse-period-101-130.json", import.meta.url)));
  console.log(JSON.stringify(revolutionShard(period, packet.factors[period], start, end, core)));
}
