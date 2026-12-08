import fs from 'node:fs';
function audit(rows){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const width=(q,r)=>{let w=q;for(let d=1;d<=r-2;d++)w=Math.min(w,q/gcd(d,q));return w};
 const choose=(a,b,L,r)=>{if(r===1)return [0,0];let lo=2;while(lo*lo<b)lo++;for(let q=Math.max(lo,r-1),ell=Math.ceil(L/a);q<ell;q++){let w=width(q,r);if(w*q>=b)return [q,w]}return null};
 const prime=q=>{if(q<2)return false;for(let d=2;d*d<=q;d++)if(q%d===0)return false;return true};
 assert(rows.length===12385&&new Set(rows.map(x=>x.slice(0,2).join(","))).size===12385,"input count");
 let hits=[],all=[],checks=0,divChecks=0,unchanged=0,origDivChecks=0,smaller=0,composite=0,partial=0,independentDivTests=0,independentSlopeTests=0,oldComposite=0,oldCompositeConverted=0;
 for(const row of rows){
   let [m,c,h,r,a,b,ell,q]=row,L=m-h-r;
   assert(c===a*b+h+r&&h>=1&&h<=4&&a>=2&&b>=2&&Math.max(a,b)<L&&L<=a*b&&ell===Math.ceil(L/a)&&q<ell&&b<=q*q&&r<=q+1,"original");
   for(let x=1;x<=a;x++){origDivChecks++;assert(L%x!==0||L/x>b,"original divisor")}
   let grid=choose(a,b,L,r),hit=null;
   if(grid){unchanged++;hit=[m,c,h,r,a,b,...grid];if(!prime(q))oldCompositeConverted++}
   else{
    outer:for(let rr=1;rr<=128;rr++)for(let hh=1;hh<=4;hh++){const n=c-hh-rr,LL=m-hh-rr;if(LL<=0||LL>n)continue;
      for(let aa=2;aa*aa<=n;aa++){checks++;if(n%aa)continue;let bb=n/aa;if(bb>=LL)continue;const gg=choose(aa,bb,LL,rr);if(!gg)continue;
        let ok=true;for(let x=1;x<=aa;x++){divChecks++;if(LL%x===0&&LL/x<=bb){ok=false;break}}if(!ok)continue;
        hit=[m,c,hh,rr,aa,bb,...gg];break outer}}
    assert(hit,"unresolved");hits.push(hit);
   }
   if(!prime(q))oldComposite++;
   const [mm,cc,hh,rr,aa,bb,k,w]=hit,LL=mm-hh-rr;
   assert(mm===m&&cc===c&&aa>=2&&bb>=2&&hh>=1&&hh<=4&&rr>=1&&cc===aa*bb+hh+rr&&Math.max(aa,bb)<LL&&LL<=aa*bb,"new arithmetic");
   // Independently check both orientations of every divisor pair.
   for(let d=1;d*d<=LL;d++){independentDivTests++;if(LL%d===0){let e=LL/d;assert(!(d<=aa&&e<=bb)&&!(e<=aa&&d<=bb),"new divisor")}}
   if(rr>1){
    assert(k>=2&&w>=1&&w<=k&&rr<=k+1&&bb<=w*k&&aa*k<LL,"grid");
    // Do not reuse gcd in the checker: direct collision tests for every
    // positive difference of column coordinates and every slope difference.
    for(let d=1;d<=rr-2;d++)for(let z=1;z<w;z++){independentSlopeTests++;assert((d*z)%k!==0,"collision")}
    if(!prime(k))composite++;if(w<k)partial++;
   }
   if(k<q)smaller++;
   all.push(hit)
 }
 return {summary:{rows:rows.length,unchangedParameters:unchanged,changedParameters:hits.length,remaining:rows.length-all.length,oldComposite,oldCompositeConverted,smaller,composite,partial,checks,divChecks,origDivChecks,independentDivTests,independentSlopeTests},hits,all};
}
const parse=s=>s.trim().split("\n").slice(1).map(x=>x.split(",").map(Number));
const rows=['../prime-power-witnesses.csv','../uncapped-affine/witnesses.csv'].flatMap(f=>parse(fs.readFileSync(new URL(f,import.meta.url),'utf8')));
const result=audit(rows);
const csv='m,c,h,r,a,b,q,width\n'+result.hits.map(x=>x.join(',')).join('\n')+'\n';
if(csv!==fs.readFileSync(new URL('replacement-witnesses.csv',import.meta.url),'utf8'))throw Error('witness table mismatch');
const expected=JSON.parse(fs.readFileSync(new URL('receipt.json',import.meta.url),'utf8')).summary;
if(JSON.stringify(result.summary)!==JSON.stringify(expected))throw Error('summary mismatch');
console.log(JSON.stringify(result.summary,null,2));
