'use strict';
// Published input tables: Hagedorn (2009), Table 1; Ziller arXiv:1903.11973v2, Table 2
// and ancillary remainders_c.txt. At m<=19 the equal arbitrary-support entries are the
// Hajdu--Saradha tabulation. This file checks deductions from the prior computations.
const rows=[[2,2],[4,4],[6,6],[10,10],[14,14],[22,22],[26,26],[34,34],[40,40],[46,46],[58,58],[66,66],[74,74],[90,90],[100,100],[106,106],[118,118],[132,132],[152,152],[174,174],[190,190],[200,200],[216,216],[234,236],[258,258],[264,264],[282,284],[300,300],[312,312],[330,332],[354,354],[378,378],[388,390],[414,420],[432,438],[450,462],[476,482],[492,500],[510,520],[538,544],[550,566],[574,588],[600,610]];
const exceptionalMaximalSupports=[{"m":35,"supports":[{"omits":[107,127,137,139],"adds":[151,157,163,173]},{"omits":[107,137,139],"adds":[151,173,193]},{"omits":[107,127,137,139],"adds":[151,157,163,173]},{"omits":[107,137,139],"adds":[151,173,193]},{"omits":[107,127,137,139],"adds":[151,157,163,173]},{"omits":[107,137,139],"adds":[151,173,193]},{"omits":[107,127,137,139],"adds":[151,157,163,173]},{"omits":[107,137,139],"adds":[151,173,193]}]},{"m":41,"supports":[{"omits":[73,113,157],"adds":[197,199,211]},{"omits":[73,157,173],"adds":[197,199,211]},{"omits":[73,157,173],"adds":[197,199,211]},{"omits":[73,113,157],"adds":[197,199,211]}]},{"m":43,"supports":[{"omits":[179,181,191],"adds":[199,223,227]},{"omits":[179,181,191],"adds":[199,223,227]}]}];
const P=[];
for(let n=2;P.length<rows.length+2;n++){
  if(!P.some(p=>n%p===0))P.push(n);
}
const certificates=[];
for(let i=0;i<rows.length;i++){
  const m=i+1,[j,J]=rows[i],p=P[i],q=P[i+1];
  const margin=j*q-J*p;
  if(margin>0){certificates.push({m,j,J,margin,disposition:'primorial'});continue;}
  if(!(j*P[i+2]>J*p && j*q>J*P[i-1]))throw Error('additional small product');
  const group=exceptionalMaximalSupports.find(x=>x.m===m);
  if(!group||group.supports.some(s=>s.omits.length===1&&s.omits[0]===p&&s.adds.length===1&&s.adds[0]===q))throw Error('maximal-support exclusion');
  const threshold=2*Math.ceil((j*q)/(2*p));
  const alternatives=[];
  for(let g=threshold;g<J;g+=2)alternatives.push(g);
  certificates.push({m,j,J,margin,onlySwap:[p,q],remainingGapValues:alternatives,disposition:alternatives.length?'one candidate':'primorial'});
}
// Direct enumeration of gcd strata, independently of the published tables.
const gcd=(a,b)=>b?gcd(b,a%b):a;
function unitGap(n){
  if(n===1)return 1;
  const u=[];for(let i=0;i<n;i++)if(gcd(i,n)===1)u.push(i);
  let best=0;for(let i=0;i<u.length;i++)best=Math.max(best,(i+1<u.length?u[i+1]:u[0]+n)-u[i]);return best;
}
const strata=[];
for(const bound of [7,11,13]){
  const primes=P.filter(x=>x<=bound),wheel=primes.reduce((a,p)=>a*p,1);
  for(let mask=0;mask<2**primes.length;mask++){
    const M=primes.filter((p,i)=>(mask>>i)&1).reduce((a,p)=>a*p,1),want=M*unitGap(wheel/M);
    const sites=[];for(let n=0;n<wheel;n++)if(gcd(n,wheel)===M)sites.push(n);
    let got=0;for(let i=0;i<sites.length;i++)got=Math.max(got,(i+1===sites.length?sites[0]+wheel:sites[i+1])-sites[i]);
    if(want!==got)throw Error('gcd strata period');
    strata.push({bound,M,gap:got});
  }
}
const receipt={sourceInputs:'Hagedorn Table 1, Hajdu--Saradha Table 1, Ziller Table 2 and remainders_c.txt',
  cases:certificates.length,primorial:certificates.filter(c=>c.disposition==='primorial').length,
  unresolved:certificates.filter(c=>c.disposition!=='primorial'),directStrata:strata.length,certificates};
if(typeof module!=='undefined')module.exports=receipt;
if(typeof require!=='undefined' && require.main===module)console.log(JSON.stringify(receipt,null,2));
