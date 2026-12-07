export function audit() {
  const high=[29,23,19,17,13,11],charge=[6,5,5,4,3,2],primes=[...high,2,3,5,7];
  const bits=(n)=>{let a=0;for(;n;n>>=1)a+=n&1;return a};
  const retained=(D,stop,i=0,state=false,cost=0,mask=0)=>{
    if(i===6)return [mask];
    const skip=retained(D,stop,i+1,state,cost,mask);
    if(!state===stop&&5*D<5*(cost+charge[i])+12*charge[i])return skip;
    return skip.concat(retained(D,stop,i+1,!state,cost+charge[i],mask|(1<<i)));
  };
  const val=(support,hit)=>support.reduce((sum,s)=>sum+((s&hit)===s?((-1)**bits(s)):0),0);
  const density=(support)=>support.reduce((sum,s)=>sum+BigInt((-1)**bits(s))*primes.reduce((n,p,i)=>s&(1<<i)?n:n*BigInt(p),1n),0n);
  const highP=primes.slice(0,6).reduce((a,p)=>a*BigInt(p),1n),lowP=primes.slice(6).reduce((a,p)=>a*BigInt(p),1n);
  const rows=[];let pointwise=0,strict=0;
  for(let D=6;D<=35;D++)for(let k=0;k<=2;k++){
    const lower=retained(D,false),upper=retained(D,true),core=[],extra=[];
    for(let low=0;low<16;low++){const rank=bits(low>>1);if(rank<=2*k)core.push(low<<6);else if(rank===2*k+1)extra.push(low<<6)}
    const merge=(a,b)=>a.flatMap(x=>b.map(y=>x|y));
    const bound=[...merge(lower,core),...merge(upper,extra)];
    if(new Set(bound).size!==bound.length)throw Error('multiplicity collision');
    const expected=density(lower)/lowP*(density(core)/highP)+density(upper)/lowP*(density(extra)/highP);
    if(density(bound)!==expected)throw Error('wrong signed density');
    for(let hit=0;hit<1024;hit++){let actual=val(bound,hit),truth=hit===0?1:0;
      if(actual>truth||actual!==val(lower,hit)*val(core,hit)+val(upper,hit)*val(extra,hit))throw Error('point estimate');
      pointwise++; if(actual<truth)strict++;
    }
    for(const term of [...lower,...upper]){let c=0;for(let i=0;i<6;i++)if(term&(1<<i))c+=charge[i];if(c>D)throw Error('excess modulus charge')}
    rows.push([D,k,lower.length,upper.length,core.length,extra.length,bound.length,String(expected)]);
  }
  return {pointwise,strict,rows};
}
import {createHash} from 'node:crypto';
const {rows,...rest}=audit();console.log(JSON.stringify({...rest,profiles:rows.length,sha256:createHash('sha256').update(JSON.stringify(rows)).digest('hex')}));
