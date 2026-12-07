import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const pre=JSON.parse(readFileSync(new URL('binary-masses.json',import.meta.url)));
const pack={x:[null,null,null,null,{binary_prefix_lower:pre.prefix},null,null,{dyadic_survival:pre.survival}]};
const S=1n<<60n;
const beta=pack.x[4].binary_prefix_lower.map((row,k)=>row.map(n=>BigInt(pack.x[7].dyadic_survival[k])+BigInt(n-1112)*S/4096n));
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function build(p,q,I,J,k) {
 const f=[0n,1n],P=BigInt(p);
 while(f.length<=12*q*Math.max(I,J)+12)f.push((f.at(-1)+f.at(-2))%P);
 const rows=new Map,labels=[];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  if(!(h%3||g%3)||Number(h%3!==0&&g%3!==0)!==k)continue;
  for(let a=0;a<I;a++)for(let b=0;b<J;b++){
   let id=labels.length;labels.push([h,g,a,b]);let buckets=new Map;
   for(let x=a;x<I*q;x+=I)for(let y=b;y<J*q;y+=J){
    let r=Number((f[2*h+12*x]+f[2*g+12*y]**2n)%P);let bit=1<<((x%q)*q+y%q);
    assert(!(bit&(buckets.get(r)??0)));buckets.set(r,(buckets.get(r)??0)|bit);
   }
   for(const [r,m] of buckets){if(!rows.has(r))rows.set(r,new Map);rows.get(r).set(id,m);}
  }
 }
 return {p,q,I,J,labels,rows};
}
function frequencies(rows,minimum) {
 const all=new Map;
 for(const [r,row] of rows){const set=[...row].filter(([i,v])=>pop(v)>=minimum).map(([i])=>i);if(set.length)all.set(r,set);}
 return all;
}
const check=(k,p,d)=>{
 const I=Math.max(2,d/10),J=Math.max(2,d/20),U=Math.max(4,I),V=Math.max(4,J);
 const tern=build(107,3,2,2,k),quin=build(2521,5,2,2,k),next=build(p,5,I,J,k);
 const a=frequencies(tern.rows,2),c=frequencies(next.rows,4);
 assert([...quin.rows].every(([,row])=>[...row.values()].every(v=>pop(v)<=2)));
 const b=new Map([[0,Array.from({length:64},(_,j)=>j)]]);
 const masks=[a,b,c].map(m=>[[],...new Set([...m.values()].map(x=>JSON.stringify(x)))].map(v=>typeof v==='string'?JSON.parse(v):v));
 const bounds=[...next.rows].flatMap(([,row])=>[...row.values()].map(pop));
 const peak=Math.max(...bounds);
 assert(peak<=4);
 const cells=16*U*V, images=[];
 for(let i=0;i<next.labels.length;i++){
  const [h,g,x,y]=next.labels[i],coarse=Math.floor(i/(I*J))*4+(x%2)*2+y%2;
  const reps=[];
  for(let u=x;u<U;u+=I)for(let v=y;v<V;v+=J)reps.push([3,7,23].map(pr=>{
   const f=[0,1];while(f.length<12*Math.max(U,V)+12)f.push((f.at(-1)+f.at(-2))%pr);
   return (f[2*h+12*u]+f[2*g+12*v]**2)%pr;
  }));
  images.push({coarse,reps});
 }
 const known=images.map(x=>Uint8Array.from({length:483},(_,s)=>x.reps.filter(c=>c[0]!==s%3&&c[1]!==Math.floor(s/3)%7&&c[2]!==Math.floor(s/21)).length));
 const seen=new Set;let min=S,tests=0,rawMax=0,rawFails=0;
 for(const t of masks[0])for(const q of [Array.from({length:64},(_,j)=>j)])for(const n of masks[2]){
  const T=new Set(t),Q=new Set(q),N=new Set(n);
  const bad=[];for(let i=0;i<images.length;i++)if(T.has(images[i].coarse)||(Q.has(images[i].coarse)&&N.has(i)))bad.push(i);
  const tag=bad.join(',');if(seen.has(tag))continue;seen.add(tag);
  rawMax=Math.max(rawMax,bad.length);
  for(let s=0;s<483;s++){
   const used=bad.reduce((sum,id)=>sum+known[id][s],0);
   const lower=beta[k][s]-BigInt(used)*S/BigInt(cells);
   if(lower<=0)rawFails++;
   if(lower<min)min=lower;
   tests++;
  }
 }
 return {parity:k,p,d,peak,phase_grid:[16,U,V],bad_mask_count:seen.size,raw_max_fine_labels:rawMax,checks:tests,failures:rawFails,minimum_binary_mass_scaled:String(min)};
};
const second=[];for(const parity of [0,1])for(const [p,d] of [[20641,40],[23735900452321,80],[2521,20],[41,20]]){const I=Math.max(2,d/10),J=Math.max(2,d/20);const tab=build(p,5,I,J,parity);const peak=Math.max(...[...tab.rows.values()].flatMap(row=>[...row.values()].map(pop)));if(p===41)assert(peak===6);else assert(peak<=2);second.push({parity,p,d,peak});}
const outputs=[];for(const k of [0,1])for(const [p,d] of [[241,40],[2161,40],[1601,80],[3041,80]])outputs.push(check(k,p,d));
assert(outputs.every(r=>r.failures===0));console.log(JSON.stringify({complete_quinary_checks:outputs,additional_peaks:second})+'\n');
