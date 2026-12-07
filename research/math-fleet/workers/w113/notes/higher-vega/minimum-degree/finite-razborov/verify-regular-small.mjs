// Original physical box-endpoint enumeration for the three remaining indices.
function finiteproof(i,c,p){
 const a=3*i-2,G=3*i-1,K=9*a-1-3*(c+p);
 const phys=Array.from({length:G+8},(_,j)=>j).filter(j=>!(c&&j===2*i-1)&&!(p&&j===G+7));
 const ext=[a,a-p-c,a-1,a-p,a-c,a-1-p,1+p,1-p];
 const w=phys.map(j=>j>=G?ext[j-G]:j===0?1+c:j===i-1?3-c:j===2*i-1?1-c:3);
 function edge(u,v){if(u>v)[u,v]=[v,u];if(v<G)return i<=v-u&&v-u<=2*i-1;if(u<G)return v<G+6&&(v-G)%3===Math.floor(u/i);if(v<G+6)return v-u===1||v-u===5;if(u<G+6)return (u-G)%2===v-G-6;return u!==v;}
 const n=w.length,N=2**n,adj=phys.map(u=>phys.reduce((b,v,j)=>b+(edge(u,v)?2**j:0),0)),sum=new Int32Array(N),edgeCost=new Int32Array(N);
 if(w.reduce((s,x)=>s+x,0)!==K)throw Error('total mass');
 let min=Infinity,count=0,policies=0,witness=null;
 for(let full=0;full<N;full++){
  if(full){const bit=full&-full,j=31-Math.clz32(bit),old=full^bit;
   sum[full]=sum[old]+w[j];edgeCost[full]=edgeCost[old]+w[j]*sum[old&adj[j]];}
  const r=K-2*sum[full];if(r<0)continue;
  function visit(pivot,r,twice){policies++;if(twice<min){min=twice;count=0;witness=[full,pivot,r];}if(twice===min)count++;}
  if(r===0){visit(null,0,2*edgeCost[full]);continue;}
  for(let unused=(N-1)^full;unused;unused&=unused-1){const j=31-Math.clz32(unused&-unused);
   if(r>=2*w[j])continue; // A full pivot is counted by its unique larger full-set vector.
   visit(phys[j],r,2*edgeCost[full]+r*sum[full&adj[j]]);}
 }
 const small=[[44,34],[34,30]],expected=i===2?small[c][p]:2*(a-p-c)*(a-1)+(a-c)*(a+1-p+c);
 if(min!==expected)throw Error('wrong physical optimum');
 return {i,c,p,sites:n,total:K,physical_masks:N,distinct_endpoint_vectors:policies,minimum_raw_twice:min,minimizing_vectors:count,witness:{full_mask_in_compact_order:witness[0],physical_pivot:witness[1],pivot_units_twice:witness[2]},physical_sites:phys};
}

const cases=[];
for(let i=2;i<=4;i++)for(let c=0;c<=1;c++)for(let p=0;p<=1;p++)cases.push(finiteproof(i,c,p));
const totals={physical_masks:cases.reduce((a,s)=>a+s.physical_masks,0),distinct_endpoint_vectors:cases.reduce((a,s)=>a+s.distinct_endpoint_vectors,0)};
process.stdout.write(JSON.stringify({schema:1,totals,cases},null,2)+'\n');
