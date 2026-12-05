// Run: node two-exception-trimmed-boxes.mjs at-least-two-exceptional.mjs at-least-two-exceptional.json two-exception-census.json two-ordered-exceptions.json
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function main(source,one,census,ordered){
 const hash=createHash('sha1').update('blob '+Buffer.byteLength(source)+'\0').update(source).digest('hex');
 if(hash!=='c6ccbc3d2e1ae5d69f668a1b3ad7fab0afc878e2')throw Error('reference code');
 const projected=new Function(source.slice(source.indexOf('const PROOFS='),source.indexOf('const inputs='))+';return projected')();
 const S=1n<<60n,Z=1n<<72n,ceil=(n,d)=>(n+d-1n)/d,qs=[2,3,5,7],lower=census.survival.map(BigInt);
 const ids=Array.from({length:16},(_,m)=>qs.map((p,i)=>i).filter(i=>m>>i&1)),cache=new Map,geo=new Map;
 function cap(h,p,unequal){if(h===1)return S;const key=h+'-'+Number(unequal);let root=geo.get(key);
 if(root===undefined){let a=0n,b=16n*S;const h4=BigInt(h)**4n,target=BigInt(unequal?3456:864)*S**3n;
 while(a+1n<b){const c=(a+b)/2n;if(c*c*c*h4>=target)b=c;else a=c}root=b;geo.set(key,b)}
 const ch=ceil(48n*S,BigInt(p)),largest=root>ch?root:ch,lin=ceil(2n*S,BigInt(h));return largest<lin?largest:lin;
 }
 function get(d){if(cache.has(d))return cache.get(d);let b=d,ex=qs.map(q=>{let k=0;while(b%q===0){b/=q;k++}return k});
 const minT=(ex[1]?6:2)*d,p=ex[0]?minT/2-1:minT+1;ex[0]=Math.max(0,ex[0]-1);
 const h=ex.map((e,i)=>qs[i]**e),area=h.map((z,i)=>z*z/(i===0&&z>1?2:1)),max=area.map((v,i)=>Number(ceil(lower[i]*BigInt(v),S)));
 const e={d,ex,h,p,area,max,certs:[]};cache.set(d,e);return e
 }
 function boxGeometry(e){
 const candidates=[];for(let a=1;a<=Math.min(e.max[0],5);a++)for(let b=1;b<=Math.min(e.max[1],5);b++)for(let f=1;f<=Math.min(e.max[2],5);f++)for(let g=1;g<=Math.min(e.max[3],5);g++){
 const cs=[a,b,f,g];let works=false;
 for(let m=1;m<15&&!works;m++){let x=1,y=1;for(let i=0;i<4;i++)if(m>>i&1)x*=cs[i];else y*=cs[i];
 // Only an actually used binary coordinate can give a nontrivial stabilizer.
 const bin=(m&1)&&cs[0]>1;works=x>(bin?2:1)&&y>4}
 if(works)candidates.push(cs)
 }
 return candidates.filter(a=>!candidates.some(b=>b.some((v,i)=>v<a[i])&&b.every((v,i)=>v<=a[i]))).map(a=>a.map((m,i)=>ceil(BigInt(m-1)*S,BigInt(e.area[i]))+1n));
 }
 const flat=Array.from({length:36},()=>[0,0]),computed=[];
 function boxFinite(e,primes){
 const options=[];let cases=0;
 for(let b=1;b<=e.max[1];b++)for(let f=1;f<=e.max[2];f++)for(let g=1;g<=e.max[3];g++){
 const counts=[0,b,f,g],base={2:['0','0']};for(let j=1;j<4;j++)base[qs[j]]={grid:flat,min:0,den:1,survive:String(ceil(BigInt(counts[j]-1)*Z,BigInt(e.area[j]))+1n)};
 let max=0,den=0;for(const [p,T] of primes){const z=projected(p,T,e.d,base);if(den&&z.den!==den)throw Error('binary grid mismatch');den=z.den;max=Math.max(max,z.totals[0].high,z.totals[1].high)}
 if(!den)throw Error('empty support');
 const threshold=[ceil(BigInt(max)*S,BigInt(den))+1n,...counts.slice(1).map((n,i)=>ceil(BigInt(n-1)*S,BigInt(e.area[i+1]))+1n)];
 cases++;if(threshold.every((v,i)=>v<lower[i]))options.push(threshold)
 }
 computed.push([e.d,cases,options.length]);
 return options.filter(a=>!options.some(b=>b.every((v,i)=>v<=a[i])&&b.some((v,i)=>v<a[i])));
 }
 const known=new Map(one.checked_factorizations.map(x=>[x.d,x.exact]));
 function getBru(e){if(e.done)return;e.done=true;e.certs=boxGeometry(e).filter(a=>a.every((v,i)=>v<=lower[i])).map(a=>['geometry',a]);if(known.has(e.d))e.certs.push(...boxFinite(e,known.get(e.d)).map(a=>['arithmetic',a]))}
 function orient(a,b){
 let available=0;for(let i=0;i<4;i++)if(a.ex[i]>b.ex[i])available|=1<<i;
 if(!available)return null;getBru(b);
 for(let U=available;U;U=(U-1)&available){let h=1;for(const i of ids[U])h*=qs[i]**(a.ex[i]-b.ex[i]);
 const cost=cap(h,a.p,(U&1)!==0&&b.ex[0]===0);for(const [label,need] of b.certs){
 let remain=S;for(const i of ids[U]){const diff=lower[i]-need[i];if(diff<=0n){remain=0n;break}remain=remain*diff/S}
 if(remain>cost)return [label,U]
 }}return null
 }
 const admitted=[],killed={};for(const [x,y] of ordered.admitted){const a=get(x),b=get(y),k=orient(a,b)||orient(b,a);if(k)killed[k[0]]=(killed[k[0]]||0)+1;else admitted.push([x,y])}
 function caps(ls){return [ls.length,ls.reduce((m,z)=>Math.max(m,z[0]),0),ls.reduce((m,z)=>Math.max(m,z[1]),0)]}
 return {input:ordered.count,rejected:killed,finite_threshold_tables:computed.sort((a,b)=>a[0]-b[0]),all:caps(admitted),without_seven:caps(admitted.filter(x=>x[0]%7)),with_seven:caps(admitted.filter(x=>x[0]%7===0)),admitted};
}
const z=process.argv.slice(2).map(s=>readFileSync(s,'utf8'));console.log(JSON.stringify(main(z[0],...z.slice(1).map(JSON.parse)),null,2));
