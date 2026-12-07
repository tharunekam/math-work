const {fieldChart}=require('./verify_bose_four_difference_fibres');
function check(v,msg){if(!v)throw Error(msg)}
function wave(q) {
 const {logs,period}=fieldChart(q,3),A=[...logs].sort((a,b)=>a-b),out=[];
 for(const numerator of [2,3,4]){
   const T=Math.floor(period*numerator/8), F=A.filter(a=>a<=T), W=A.filter(a=>T<a&&a<=2*T);
   const fullGaps=new Set();for(const a of F)for(const b of F)if(a>b)fullGaps.add(a-b);
   for(const P of [F,F.filter((a,i)=>i%3!==0)]){
     const pp=[];for(const a of P)for(const b of P)pp.push(a+b);
     for(const H of [Math.floor(Math.cbrt(T)**2),Math.floor(T/6)]){
       const hits=new Set();for(let i=0;i<W.length;i++)for(let j=0;j<i;j++){
         const d=W[i]-W[j];if(d>H)continue;
         check(!hits.has(d)&&!fullGaps.has(d),'native or repeated lag');hits.add(d);
       }
       const histogram=new Uint32Array(H+1);
       for(const s of pp)for(const t of pp){const d=s-t;if(d>0&&d<=H)histogram[d]++}
       for(const d of hits)check(!histogram[d],'old four-point value at common hole');
       const M=8*T, base=BigInt(P.length)**4n, divisor=BigInt(M);
       let err=0n;for(let d=1;d<=H;d++)if(!fullGaps.has(d)){
         let diff=BigInt(histogram[d])*divisor-base;err+=diff*diff;
       }
       const lower=BigInt(hits.size)*base*base;check(err>=lower,'variance lower bound');
       out.push({q,T,old:F.length,retained:P.length,terminal:W.length,H,distinctCommonHoles:hits.size,
         squaredErrorNumerator:String(err),certifiedHoleNumerator:String(lower),denominator:String(divisor**2n)});
     }
   }
 }
 return out;
}
console.log(JSON.stringify([...wave(43),...wave(67)],null,2));
