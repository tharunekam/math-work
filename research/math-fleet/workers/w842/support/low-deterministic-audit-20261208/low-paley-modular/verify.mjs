import fs from 'node:fs';
function audit(raw){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const rows=raw.trim().split("\n").slice(1).map(s=>s.split(",").map(Number));
 const max=Math.max(...rows.map(r=>r[2])),spf=new Uint32Array(max+1),prev=new Uint32Array(max+1);
 for(let i=2;i<=max;i++){if(!spf[i])for(let j=i;j<=max;j+=i)if(!spf[j])spf[j]=i;prev[i]=spf[i]===i?i:prev[i-1]}
 function div(n){let ds=[1];while(n>1){const p=spf[n],k=ds.length;let pow=1;while(n%p===0){n/=p;pow*=p;for(let i=0;i<k;i++)ds.push(ds[i]*pow)}}return ds.sort((a,b)=>a-b)}
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 let cachedM=0,ldiv={};
 function search(m,c){if(cachedM!==m){cachedM=m;ldiv={}}
  for(let r=1;r<=12;r++)for(let h=1;h<=4;h++){const L=m-h-r,P=c-h-r,ld=ldiv[L]??(ldiv[L]=div(L));for(const a of div(P)){const b=P/a;if(a<2||b<2||a>=L||b>=L)continue;const ell=Math.ceil(L/a);if(ell>b||ld.some(d=>d<=a&&L/d<=b))continue;if(r===1)return [h,r,a,b,ell,0];const q=prev[ell-1];if(q>=2&&r<=q+1&&b<=q*q)return [h,r,a,b,ell,q];if(r===2){let cap=17,cl=3;while(cap<b){cap*=17;cl*=3}if(ell>cl)return [h,r,a,b,ell,-1]}}}return null
 }
 let counts={one:0,plane:0,paley:0,unresolved:0},seen=new Set(),paley=[];
 for(const [m,first,last] of rows){assert(m>=3531&&m<=14302&&first>25*m&&last<512*m&&(last-first)%6===0&&(first-m)%3===0,"progression");for(let c=first;c<=last;c+=6){let key=m+":"+c;assert(!seen.has(key),"duplicate");seen.add(key);const w=search(m,c);if(!w){counts.unresolved++;continue}counts[w[5]===0?"one":w[5]>0?"plane":"paley"]++;if(w[5]<0)paley.push([m,c,...w])}}
 assert(seen.size===253144&&counts.one===159334&&counts.plane===78486&&counts.paley===2938&&counts.unresolved===12386,"baseline");
 let replacements=[],fallback=[],candidateTests=0,divisorChecks=0,collisionChecks=0,modulusTests=0;
 const base=[];for(let i=1;i<17;i++)if([1,2,4,8,9,13,15,16].includes(i))base.push(i);const qs=new Set(base);
 let subsets=0;for(let i=0;i<17;i++)for(let j=i+1;j<17;j++)for(let k=j+1;k<17;k++)for(let l=k+1;l<17;l++){const a=[i,j,k,l];let color=[];for(let x=0;x<4;x++)for(let y=x+1;y<4;y++)color.push(qs.has(a[y]-a[x]));assert(color.some(Boolean)&&color.some(x=>!x),"base monochromatic K4");subsets++}
 for(const [m,c,oh,orr,oa,ob,oe,oq] of paley){
  let hit=null;
  outer:for(let r=1;r<=128;r++)for(let h=1;h<=4;h++){
   let L=m-h-r,P=c-h-r,ld=div(L);
   for(let a of div(P)){candidateTests++;let b=P/a;if(a<2||b<2||Math.max(a,b)>=L||L>P||ld.some(d=>d<=a&&L/d<=b))continue;
    if(r===1){hit=[m,c,h,r,a,b,0];break outer}
    let ell=Math.ceil(L/a);
    for(let q=ell-1;q>=Math.max(2,r-1)&&q*q>=b;q--){modulusTests++;let ok=true;for(let d=1;d<=r-2;d++)if(gcd(d,q)!==1){ok=false;break}if(ok){hit=[m,c,h,r,a,b,q];break outer}}
   }
  }
  if(hit){let [mm,cc,h,r,a,b,q]=hit,L=mm-h-r;assert(mm===m&&cc===c&&a*b+h+r===c&&Math.max(a,b)<L&&L<=a*b,"arithmetic");for(let d=1;d*d<=L;d++){divisorChecks++;if(L%d===0){let e=L/d;assert(!(d<=a&&e<=b)&&!(e<=a&&d<=b),"divisor")}}
    if(r>1){assert(q>=2&&q>=r-1&&a*q<L&&b<=q*q,"grid");for(let d=1;d<=r-2;d++)for(let z=1;z<q;z++){collisionChecks++;assert(d*z%q!==0,"collision")}}
    replacements.push(hit);
  }else{let L=m-oh-orr,cap=17,cl=3,depth=1;while(cap<ob){cap*=17;cl*=3;depth++}assert(orr===2&&c===oa*ob+oh+orr&&Math.max(oa,ob)<L&&L<=oa*ob&&oa*cl<L,"fallback");for(let d=1;d*d<=L;d++){divisorChecks++;if(L%d===0){let e=L/d;assert(!(d<=oa&&e<=ob)&&!(e<=oa&&d<=ob),"fallback divisor")}}fallback.push([m,c,oh,orr,oa,ob,depth,cl,cap])}
 }
 return {summary:{progressions:rows.length,pairs:seen.size,counts,replacements:replacements.length,fallback:fallback.length,candidateTests,modulusTests,divisorChecks,collisionChecks,baseFourSubsets:subsets},replacements,fallback}
}
const result=audit(fs.readFileSync(process.argv[2]??new URL('../../finite-low-bridge-20261208/finite-gaps.csv',import.meta.url),'utf8'));
const csv=(hdr,rows)=>hdr+"\n"+rows.map(x=>x.join(",")).join("\n")+"\n";
for(const [name,header,rows] of [['replacements.csv','m,c,h,r,a,b,q',result.replacements],['fallback.csv','m,c,h,r,a,b,depth,clique_bound,capacity',result.fallback]])if(csv(header,rows)!==fs.readFileSync(new URL(name,import.meta.url),'utf8'))throw Error(name+' mismatch');
if(JSON.stringify(result.summary)!==JSON.stringify(JSON.parse(fs.readFileSync(new URL('receipt.json',import.meta.url),'utf8')).summary))throw Error('receipt mismatch');
console.log(JSON.stringify(result.summary,null,2));
