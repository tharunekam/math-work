function range(limit=1048576) {
  const masks=[];for(let w=16;w<4*limit;w*=2)masks.push((1n<<BigInt(w))-1n);
  function fold(x,bits){if(bits<=16)return Number(x);let top=Math.ceil(Math.log2(bits/16));for(let i=top-1;i>=0;i--){const n=16*(2**i);x=(x&masks[i])^(x>>BigInt(n));}return Number(x);}
  const n=65536,first=new Int32Array(n);first.fill(-1);const last16=new Uint16Array(17);let total=0,r=1n,actualMax=0,records=[];
  for(let age=0;age<=limit+16;age++){last16[age%17]=fold(r,2*age+1);if(age>=16){const T=age-16,v=last16[age%17]^last16[T%17];if(first[v]<0){first[v]=T;total++;actualMax=T;if(total===n)break;}if(T>0&&!(T&(T-1)))records.push([T,total]);}
    r=(r<<2n)^((r<<1n)|r);}
  return {limit,coverage:total,last_discovery:actualMax,records,missing:Array.from(first).map((t,k)=>t<0?k:-1).filter(k=>k>=0),first:[...first]};}

function verify(first) {
  const limit=Math.max(...first), origin=16*Math.ceil((limit+16)/16);
  const needed=new Set(), wanted=new Map();for(let b=0;b<first.length;b++){const t=first[b];if(t<0)throw Error("missing "+b);needed.add(t);needed.add(t+16);wanted.set(t,b);}
  const ages=new Uint16Array(17),mask=[];for(let w=16;w<=2*origin+32;w*=2)mask.push((1n<<BigInt(w))-1n);
  let r=1n<<BigInt(origin),hits=0;
  for(let t=0;t<=limit+16;t++){
    if(needed.has(t)){
      let x=r;for(let s=mask.length-1;s>=0;s--){const w=BigInt(16*2**s);x=(x&mask[s])^(x>>w);}
      const byte=Number(x),d=t%16;ages[t%17]=((byte<<d)|(byte>>>(16-d)))&65535;
    }
    if(t>=16 && wanted.has(t-16)){if((ages[t%17]^ages[(t-16)%17])!==wanted.get(t-16))throw Error(t);hits++;}
    r=(r<<1n)^(r|(r>>1n));
  }
  return {first_complete_time:limit,number_of_distinct_witnesses:hits,checked_by_stationary_rows:true};
}
const result = range();
if(result.coverage!==65536||result.last_discovery!==792806) throw Error('Wrong coverage');
const verification = verify(result.first);
import { createHash } from 'node:crypto';
const sha256 = createHash('sha256').update(result.first.join(',')).digest('hex');
console.log(JSON.stringify({coverage:result.coverage, last: result.last_discovery, first_ages_sha256:sha256, verification}, null, 2));
