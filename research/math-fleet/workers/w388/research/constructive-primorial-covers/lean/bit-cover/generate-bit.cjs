'use strict';
/* Emit kernel-checkable row bitmaps from a published primorial gap.
 * One theorem per interval keeps the kernel's numeric normal-form cache bounded.
 * Only congruence rows which actually own a site in this interval are included.
 */
function primesThrough(bound) {
  const composite=new Uint8Array(bound+1), out=[];
  for(let p=2;p<=bound;p++)if(!composite[p]){
    out.push(p);
    for(let m=p*p;m<=bound;m+=p)composite[m]=1;
  }
  return out;
}
function modularInverse(a,p) {
  let r=p,s=a,t=0,u=1;
  while(s){const q=Math.floor(r/s);[r,s]=[s,r-q*s];[t,u]=[u,t-q*u];}
  if(r!==1)throw Error('The row moduli are not coprime');
  return (t%p+p)%p;
}
function uscore(v,m){return (v%m+m)%m}
function pairwise(items,fn) {
  let level=0;
  while(items.length>1){
    const next=[];
    for(let i=0;i<items.length;i+=2)next.push(i+1<items.length?fn(items[i],items[i+1],level,i/2):items[i]);
    items=next;level++;
  }
  if(!items.length)throw Error('Empty row family');
  return items[0];
}
function emit(rec,chunkSize) {
  if(!Number.isSafeInteger(chunkSize)||chunkSize<1)throw Error('Interval width must be positive');
  const pp=primesThrough(rec.last_prime), rr=rec.residues;
  if(pp.length!==rec.prime_count||rr.length!==pp.length||rec.gap<2)throw Error('Bad source shape');
  let anchor=0n,period=1n;
  for(let j=0;j<pp.length;j++){
    const p=pp[j],q=BigInt(p),r=rr[j];
    if(!Number.isInteger(r)||r<=0||r>=p||rec.gap%p===r)throw Error('Gap endpoints');
    const inv=modularInverse(Number(period%q),p);
    const factor=uscore((p-r-Number(anchor%q))*inv,p);
    anchor+=period*BigInt(factor);period*=q;
  }
  const width=rec.gap-1,own=new Int32Array(width+1).fill(-1);
  for(let j=0;j<pp.length;j++){
    const p=pp[j],r=rr[j];if((anchor+BigInt(r))%BigInt(p)!==0n)throw Error('CRT certificate');
    for(let t=r;t<=width;t+=p)if(own[t]<0)own[t]=j;
  }
  const out=['import BitCover','','namespace W388BitNumerical'+pp.length,
    'open W388CoverCertificate W388BitCover','',
    'set_option maxRecDepth 100000','set_option maxHeartbeats 8000000','',
    'def anchor : Nat := 0x'+anchor.toString(16),''];
  const segments=[];let totalRows=0,maxRows=0,totalBytes=0;
  for(let offset=0;offset<width;offset+=chunkSize){
    const n=Math.min(chunkSize,width-offset),used=new Set();
    for(let s=offset+1;s<=offset+n;s++){if(own[s]<0)throw Error('Uncovered site '+s);used.add(own[s]);}
    const rowList=[];let mask=0n;
    for(const j of [...used].sort((a,b)=>a-b)){
      const p=pp[j],r=uscore(rr[j]-offset,p);
      const count=1+Math.floor((n-r)/p),depth=Math.ceil(Math.log2(count));
      if(count<1)throw Error('Unused row');
      let m=1n;for(let k=0;k<depth;k++)m|=m<<BigInt(p*2**k);
      mask|=m<<BigInt(r);
      rowList.push('(.one '+p+' '+r+' '+depth+')');
    }
    const want=(2n**BigInt(n)-1n)<<1n;
    if((mask&want)!==want)throw Error('Generated bitmap misses a site');
    const rowName='rows'+offset,thm='segment'+offset;
    out.push('private def '+rowName+' : Rows :=', '  '+pairwise(rowList,(l,r)=>'(.merge '+l+' '+r+')'),'',
      'private theorem '+thm+' : ∀ i, '+(offset+1)+' ≤ i → i < '+(offset+n+1)+
      ' → HasSmallDivisor anchor '+rec.last_prime+' i :=',
      '  Rows.coversFrom anchor '+offset+' '+rec.last_prime+' '+n+' '+rowName+
      ' (by decide +kernel) (by decide +kernel)','');
    segments.push({name:thm,start:offset+1,n});
    totalRows+=rowList.length;maxRows=Math.max(maxRows,rowList.length);
  }
  const root=pairwise(segments,(l,r,k,i)=>{
    const name='combined'+k+'_'+i;if(l.start+l.n!==r.start)throw Error('Segment boundaries');
    out.push('private theorem '+name+' : ∀ i, '+l.start+' ≤ i → i < '+(r.start+r.n)+
      ' → HasSmallDivisor anchor '+rec.last_prime+' i :=',
      '  join (start := '+l.start+') (m := '+l.n+') (n := '+r.n+') '+l.name+' '+r.name,'');
    return {name,start:l.start,n:l.n+r.n};
  });
  out.push('theorem small_divisors : ∀ n, 1 ≤ n → n ≤ '+width+
    ' → HasSmallDivisor anchor '+rec.last_prime+' n := by','  intro n lo hi',
    '  exact '+root.name+' n lo (by omega)','','#print axioms small_divisors','',
    'end W388BitNumerical'+pp.length,'');
  return {source:out.join('\n'),stats:{gap:rec.gap,width,cutoff:rec.last_prime,chunk_size:chunkSize,
    windows:segments.length,row_occurrences:totalRows,largest_row_window:maxRows,
    modulus_bits:period.toString(2).length,anchor_bits:anchor.toString(2).length}};
}
if(require.main===module){
  const fs=require('node:fs'),crypto=require('node:crypto');
  const [input,file,stride,selector]=process.argv.slice(2);
  const raw=JSON.parse(fs.readFileSync(input,'utf8')),record=Array.isArray(raw)?
    raw.find(x=>x.prime_count===Number(selector)):raw;
  if(!record)throw Error('Missing selected input');
  const {source,stats}=emit(record,Number(stride));fs.writeFileSync(file,source);
  console.log(JSON.stringify({...stats,source_sha256:crypto.createHash('sha256').update(source).digest('hex')}));
}
