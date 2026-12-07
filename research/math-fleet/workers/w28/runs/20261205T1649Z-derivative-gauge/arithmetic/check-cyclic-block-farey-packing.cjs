"use strict";
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a<0n?-a:a;}
function ensure(ok,reason){if(!ok)throw Error(reason);}
function run(){
 const small=[5,7,11,13,17,19,23,29,31,37,41,43,47,53].map(BigInt), ds=[];
 function extend(start,d,phi,k,min){
  if(k){ensure(gcd(d,phi)===1n,"cyclic block");ds.push({d,phi,t:d-phi,k,min});}
  if(k===5)return;
  for(let i=start;i<small.length;i++){
   const p=small[i];if(gcd(d,(p-1n))!==1n||gcd(p,phi)!==1n)continue;
   extend(i+1,d*p,phi*(p-1n),k+1,k?min:p);
  }
 }
 extend(0,1n,1n,0,0n);
 const tests=[[9n,2n],[7n,1n],[12n,1n],[37n,5n],[75n,4n],[164n,9n]];
 for(let i=0;i<ds.length;i+=Math.max(1,Math.floor(ds.length/48))){
  const r=ds[i],M=1n<<BigInt(r.k-1); const a=2n*r.d*r.t-M,b=2n*r.t*r.t;
  if(a>4n*b)tests.push([a,b]);
 }
 const counts={cyclic_blocks:ds.length,rational_centres:tests.length,accepted_block_occurrences:0,
  occurrences_with_four_or_more_primes:0,exact_core_identities:0,dyadic_cells:0,
  multiple_member_cells:0,parity_determinants:0,max_cell_size:0};
 for(const [rawN,rawD]of tests){
  const g=gcd(rawN,rawD),qn=rawN/g,qd=rawD/g;
  for(let h=1;h<=5;h++)for(const C of [1n,4n,64n,256n]){
   const M=1n<<BigInt(h-1),bins=new Map();
   for(const r of ds){
    if(r.k<h)continue;
    const diff=r.d*qd-r.t*qn;
    if(diff<=0n||r.t*diff>C*M*qd)continue;
    ensure(r.t>=M&&r.phi%M===0n&&r.min*qd>qn,"block support bound");
    counts.accepted_block_occurrences++;if(r.k>=4)counts.occurrences_with_four_or_more_primes++;
    // Use B=6, coprime to every element of the table. x=(phi(B)/B)(1-1/q).
    const B=6n,phiB=2n,xn=phiB*(qn-qd),xd=B*qn;
    const defectB=phiB*xd-xn*B,defectM=phiB*r.phi*xd-xn*B*r.d;
    ensure(defectM>0n&&defectM*qd===defectB*diff,"defect ratio");
    ensure(r.d*qd===qn*r.t+diff,"reduced slope");counts.exact_core_identities++;
    let top=1n,bot=1n;
    if(qd>=diff){while(2n*top*diff<=qd)top*=2n;}
    else{while(qd*bot<diff)bot*=2n;}
    ensure(top*diff<=qd*bot&&qd*bot<2n*top*diff,"dyad");
    const key=top+"/"+bot;if(!bins.has(key))bins.set(key,{top,bot,rows:[]});
    bins.get(key).rows.push(r);
   }
   for(const {top,bot,rows}of bins.values()){
    ensure(rows.filter(r=>r.t*bot<M*top).length<=1,"two small denominators");
    ensure(rows.every(r=>r.t*bot<=2n*C*M*top),"upper denominator");
    ensure(BigInt(rows.length)<=2n+4n*C*C,"cell cardinality");counts.dyadic_cells++;
    if(rows.length>1)counts.multiple_member_cells++;counts.max_cell_size=Math.max(counts.max_cell_size,rows.length);
    for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
     const z=rows[i].d*rows[j].t-rows[j].d*rows[i].t;
     ensure(z!==0n&&z%M===0n,"determinant parity");counts.parity_determinants++;
    }
   }
  }
 }
 ensure(counts.multiple_member_cells>0&&counts.occurrences_with_four_or_more_primes>0,"controls");
 return counts;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
