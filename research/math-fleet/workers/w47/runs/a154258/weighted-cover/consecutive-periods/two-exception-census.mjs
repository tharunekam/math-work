// Run: node two-exception-census.mjs at-least-two-exceptional.json two-exceptions-three.json two-exceptions-five.json two-exceptions-seven.json
import {readFileSync} from 'node:fs';
const S=1n<<60n,qs=[2,3,5,7],ceil=(n,d)=>(n+d-1n)/d;
function census(prior,three,five,seven){
 const survival=[prior.dyadic_survival.map(BigInt).reduce((a,b)=>a<b?a:b),...([three.survive,five.survive,seven.new_survival].map(x=>BigInt(x)/4096n))];
 const sizes=[14,5,2,1],sets=[];
 for(let mask=1;mask<16;mask++){let lower=S;for(let j=0;j<4;j++)if(mask>>j&1)lower=lower*survival[j]/S;sets.push([mask,lower])}
 function cap(H,p,binary){if(H===1)return S;const h=BigInt(H),loChar=ceil(48n*S,p);
 let a=0n,b=16n*S,threshold=(binary?3456n:864n)*S**3n,hh=h**4n;
 while(a+1n<b){const c=(a+b)/2n;if(c*c*c*hh>=threshold)b=c;else a=c}
 const m=b>loChar?b:loChar,lin=ceil(2n*S,h);return lin<m?lin:m;
 }
 const orders=[];for(let a=0;a<=sizes[0];a++)for(let e=0;e<=sizes[1];e++)for(let f=0;f<=sizes[2];f++)for(let g=0;g<=sizes[3];g++){
 const ex=[a,e,f,g];if(Number(e>0)+Number(f>0)+Number(g>0)<2 && !(a>=2&&(e||f||g)))continue;
 const d=2**a*3**e*5**f*7**g,ordinary=[Math.max(0,a-1),e,f,g],vals=ordinary.map((x,i)=>qs[i]**x);
 const support=ordinary.reduce((s,x,i)=>s+(x?1<<i:0),0),tlo=(e>0?6:2)*d,pmin=BigInt(a===0?tlo+1:tlo/2-1);
 const caps=Array(16).fill(S);for(const [mask] of sets){let H=1;for(let i=0;i<4;i++)if(mask>>i&1)H*=vals[i];caps[mask]=cap(H,pmin,!!((mask&1)&&ordinary[0]))}
 orders.push({d,ex,ordinary,vals,support,caps});
 }
 orders.sort((a,b)=>a.d-b.d);
 let initial=0;const killed={},admitted=[],maxCommon=[0,0,0,0],smallByMode={};
 function reject(k){killed[k]=(killed[k]||0)+1}
 function binaryPrivate(a,b){return a.some((e,j)=>e>b[j]&&survival[j]*BigInt(qs[j])**BigInt(e-b[j])>2n*S)}
 function colors(B,C){const dims=qs.map((p,i)=>{const e=Math.min(B.ordinary[i],C.ordinary[i]);if(!e)return 1;
 const H=BigInt(p)**BigInt(e),area=i===0?H*H/2n:H*H;return Number(ceil(survival[i]*area,S))});const common=B.support&C.support;
 const c=n=>n*(n-1)/2;for(let mask=1;mask<16;mask++){if((mask&common)!==mask||mask===common)continue;
 let u=1,v=1;for(let i=0;i<4;i++)if(mask>>i&1)u*=dims[i];else v*=dims[i];if(u<3||v<2)continue;
 // A subcollection of 128 distinct projections suffices; the products in this test stay exactly representable integers.
 u=Math.min(u,128);v=Math.min(v,128);const same=c(Math.floor(u/2))+c(Math.ceil(u/2)),weak=mask&1?Math.floor(u/2):0;
 if((same-weak)*v>8*c(u))return true
 }return false}
 for(let i=0;i<orders.length;i++)for(let j=i;j<orders.length;j++){initial++;const a=orders[i],b=orders[j];
 if(a.ex[3]!==b.ex[3]){reject('unshared_seven');continue}
 if(a.ex[1]>2&&b.ex[1]>2||Math.abs(a.ex[1]-b.ex[1])>3||a.ex[2]>1&&b.ex[2]>1||Math.abs(a.ex[2]-b.ex[2])>1||Math.min(a.ordinary[0],b.ordinary[0])>4||Math.abs(a.ordinary[0]-b.ordinary[0])>9){reject('private_digit_bounds');continue}
 if(!(a.support&b.support)){reject('disjoint');continue}
 if(binaryPrivate(a.ordinary,b.ordinary)&&binaryPrivate(b.ordinary,a.ordinary)){reject('independent_private_digits');continue}
 let no=false;for(const [m,rho] of sets)if((m&(a.support|b.support))===m&&a.caps[m]+b.caps[m]<rho){no=true;break}
 if(no){reject('joint_coordinate_density');continue}
 if(colors(a,b)){reject('two_colour_four_intersections');continue}
 admitted.push([a.d,b.d]);for(let t=0;t<4;t++)maxCommon[t]=Math.max(maxCommon[t],Math.min(a.ex[t],b.ex[t]));
 }
 const maxSmall=Math.max(...admitted.map(x=>x[0])),maxBig=Math.max(...admitted.map(x=>x[1]));
 for(const r of admitted){const key=r[0]%7===0?'with_seven':'without_seven';if(!smallByMode[key])smallByMode[key]={count:0,max_smaller:0,max_larger:0};
 const z=smallByMode[key];z.count++;z.max_smaller=Math.max(z.max_smaller,r[0]);z.max_larger=Math.max(z.max_larger,r[1])}
 return {survival_scale:String(S),survival:survival.map(String),unique_orders:orders.length,initial_unordered_pairs:initial,rejections:killed,remaining_pairs:admitted.length,max_smaller:maxSmall,max_larger:maxBig,max_common_exponents:maxCommon,by_seven:smallByMode,admitted};
}
const files=process.argv.slice(2).map(s=>JSON.parse(readFileSync(s,'utf8')));console.log(JSON.stringify(census(...files),null,2));
