// Run: node two-ordered-exceptions.mjs two-exception-census.json at-least-two-exceptional.json exceptional-periods-refined.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,qs=[2,3,5,7];
function run(census,one,refined,original){
 const lower=census.survival.map(BigInt),old=[BigInt(one.dyadic_survival[0]),BigInt(one.ternary_survival)/4096n,BigInt(refined.quinary.survive)/4096n,BigInt(original.q57.find(x=>x.q===7).survive)/4096n];
 const oldMargin=[265n,668n,40n,3506n];const mu=Array(16).fill(S),ids=Array.from({length:16},(_,m)=>qs.map((_,i)=>i).filter(i=>m>>i&1));
 for(let m=1;m<16;m++)for(const t of ids[m])mu[m]=mu[m]*lower[t]/S;
 const cache=new Map,geoms=new Map;
 function upper(h,p,bin){if(h===1)return S;const k=h+'|'+Number(bin);let geo=geoms.get(k);
 if(geo===undefined){let a=0n,b=16n*S;const H=BigInt(h)**4n,t=(bin?3456n:864n)*S**3n;while(a+1n<b){const x=(a+b)/2n;if(x**3n*H>=t)b=x;else a=x}geo=b;geoms.set(k,geo)}
 const lin=ceil(2n*S,BigInt(h)),chr=ceil(48n*S,BigInt(p)),c=geo>chr?geo:chr;return lin<c?lin:c;
 }
 function entry(n){if(cache.has(n))return cache.get(n);let temp=n;const e=[];for(const p of qs){let k=0;while(temp%p===0){temp/=p;k++}e.push(k)}if(temp!==1)throw Error('factor');
 const lo=(e[1]?6:2)*n,delta=[Math.max(0,e[0]-1),...e.slice(1)],p=e[0]===0?lo+1:lo/2-1;
 const H=delta.map((x,i)=>qs[i]**x),caps=ids.map(js=>upper(js.reduce((z,i)=>z*H[i],1),p,js.includes(0)&&delta[0]>0));
 const ent={n,e,delta,H,p,caps};cache.set(n,ent);return ent;
 }
 function robust(U,f){
 for(let primary=0;primary<4;primary++){let fraction=S;for(const q of ids[U]){
 // Lower bounds have been floored at scale S. Subtract one more unit for the old real-to-integer conversion.
 const gain=lower[q]-old[q]-1n+(q===primary?S/oldMargin[q]:0n);
 if(gain<=0n){fraction=0n;break}fraction=fraction*gain/S;
 }if(f<fraction)return true}return false;
 }
 function viable(x,y,k){if(!k)return x<S&&y<S;
 // x,y are upward-rounded ratios. Strict feasible rational split is sufficient for a rigorous exclusion.
 let a=0,b=65536;const den=65536n**BigInt(k);
 while(a+1<b){const m=(a+b)>>1;if(S*BigInt(m)**BigInt(k)>x*den)b=m;else a=m}
 return b<65536&&S*BigInt(65536-b)**BigInt(k)>y*den;
 }
 function orient(A,B){
 let free=0;for(let i=0;i<4;i++)if(A.delta[i]>B.delta[i])free|=1<<i;
 for(let U=free;U;U=(U-1)&free){let h=1;for(const i of ids[U])h*=qs[i]**(A.delta[i]-B.delta[i]);
 const fee=upper(h,A.p,(U&1)!==0&&B.delta[0]===0);
 if(robust(U,fee))return ['robust',U,0];
 if(fee>=mu[U])continue;
 const x=ceil(fee*S,mu[U]);for(let V=1;V<16;V++){if(B.caps[V]>=mu[V])continue;
 const y=ceil(B.caps[V]*S,mu[V]);if(viable(x,y,ids[U&V].length))return ['split',U,V]}
 }return null;
 }
 const left=[],cut={};for(const [x,y] of census.admitted){const a=entry(x),b=entry(y),ab=orient(a,b),ba=ab?null:orient(b,a);const r=ab||ba;if(r)cut[r[0]]=(cut[r[0]]||0)+1;else left.push([x,y])}
 const max=(z,idx)=>z.reduce((a,b)=>Math.max(a,b[idx]),0),by={};for(const mode of [false,true]){const t=left.filter(([a])=>(a%7===0)===mode);by[mode?'with_seven':'without_seven']=[t.length,max(t,0),max(t,1)]};
 return {input:census.remaining_pairs,eliminated:cut,count:left.length,max_smaller:max(left,0),max_larger:max(left,1),by_seven:by,admitted:left};
}
const fs=process.argv.slice(2).map(p=>JSON.parse(readFileSync(p,'utf8')));console.log(JSON.stringify(run(...fs),null,2));
