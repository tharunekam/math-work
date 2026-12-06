import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function verify(rows,cert){
 const idx=Array.from({length:16},(_,i)=>i),edge=idx.flatMap(i=>idx.filter(j=>i<j&&((rows[i]>>>j)&1)).map(j=>[i,j])),xs=cert.selectors;
 if(xs.length!==6||!xs.every(x=>x.length===256)||edge.length!==41)throw Error('wrong dimensions or original graph');
 const values=xs.map((row,k)=>row.map((n,atom)=>{
  const to=atom>>4, from=atom&15;
  if(!Number.isSafeInteger(n)||n<0||n>=3**16)throw Error('invalid numeric encoding');
  const a=idx.map(i=>Math.floor(n/3**i)%3),c=idx.map(i=>1+(i===to)-(i===from)-a[i]);
  if(c.some(z=>z<0)||a.reduce((p,z)=>p+z,0)!==8||c.reduce((p,z)=>p+z,0)!==8)throw Error('invalid half or complement');
  return [a,c];
 }));
 const hist={};let example,maximum=-1,count=0;
 for(let i=0;i<256;i++)for(let j=0;j<=i;j++){
  let total=0;
  for(let k=0;k<6;k++){const [s,t]=values[k][i],[a,b]=values[k][j];for(const [v,q]of edge)total+=s[v]*a[q]+s[q]*a[v]+t[v]*b[q]+t[q]*b[v]}
  hist[total]=(hist[total]||0)+1;if(total>maximum){maximum=total;example=[i,j]}count++;
 }
 if(count!==32896||maximum!==122||25*maximum>=2*6*16**2)throw Error('failed continuous mixed upper bound');
 return {integral_half_vectors:6*256,checked_boxes:6*256*16,generator_pairs:count,polarized_terms_per_pair:6*41*4,
  original_edges:edge.length,max_integer:maximum,denominator:2*6*16**2,maximizing_pair:example,attaining_count:hist[maximum],
  histogram:hist,uniform_l1_radius:'1/8',combined_unordered_bound:'61/1536',single_unordered_bound:'61/3072',combined_strict_margin:'11/38400'};
}
const original=readFileSync(process.argv[2]);
if(createHash('sha256').update(original).digest('hex')!=='7c8663944199cc3efd5fcdd06e3752ea55c8a0c85dd03afe39664673506cd39e')throw Error('wrong canonical Vega16 source');
const graph=JSON.parse(readFileSync(process.argv[3],'utf8'));
if(graph.canonical_source_sha256!=='7c8663944199cc3efd5fcdd06e3752ea55c8a0c85dd03afe39664673506cd39e'||JSON.stringify(graph.rows)!=='[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]')throw Error('wrong graph rows');
console.log(JSON.stringify(verify(graph.rows,JSON.parse(readFileSync(process.argv[4],'utf8'))),null,2));
