import {readFileSync} from 'node:fs';

function auditPackedOwners(lean, lower) {
  const familyList = [...lean.match(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[([\s\S]*?)\]/)[1].matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  function readPages(name) { return [...lean.match(new RegExp('private def '+name+' : Array ℕ := #\\[([\\s\\S]*?)\\]'))[1].matchAll(/0x[0-9a-f]+/g)].map(m=>BigInt(m[0])); }
  const dp=readPages('displacements'),tags=readPages('tags');
  const g=Number(lean.match(/field displacements 10 \(k%(\d+)\)/)[1]);
  const m=Number(lean.match(/field tags 10 \(\(k%(\d+)\+delta\)%\d+\)/)[1]);
  const screens=[3850,1936,3875].map(q=>[q,BigInt(lean.match(new RegExp('def mask'+q+' : Nat := (0x[0-9a-f]+)'))[1])]);
  const field=(a,i)=>Number(a[Math.floor(i/128)]>>BigInt(10*(i%128))&1023n);
  const rows=new Map(), owners=new Set();
  let tested=0, unassignedTrivial=0, cap=0;
  function leaf(k,p) {
    if(!screens.every(([q,bits])=>Boolean(bits>>BigInt(k%q)&1n)))return;
    const row=k%32151401;rows.set(row,(rows.get(row)||0)+1);cap=Math.max(cap,rows.get(row));
    if(p<=lower){unassignedTrivial++;return;}
    const slot=(k%m+field(dp,k%g))%m,id=field(tags,slot),t=familyList[id];
    if(!t)throw Error('out of range stock family index');
    const [a,d,f]=t.map(BigInt);
    if((5n*a*a*d+1n)%f!==0n||(p+f)%(5n*a*d)!==0n)throw Error('incorrect packed owner');
    owners.add(id);tested++;
  }
  const maskText=lean.match(/def masks : List \(ℕ × ℕ\) := \[([^\]]+)\]/)[1];
  const masks=[...maskText.matchAll(/\((\d+),(\d+)\)/g)].map(([,qText,bitText])=>{
    const q=Number(qText), bits=BigInt(bitText);
    const residues=Array.from({length:q},(_,r)=>Number(bits>>BigInt((278460*r+1)%q)&1n));
    return {q,residues};
  });
  // First five congruences form pairwise-coprime progression classes in k, p=278460k+1.
  let stride=1, classes=[0];
  for(const m of masks.slice(0,5)) {
    const next=[];
    for(const r of classes) for(let t=0;t<m.q;t++) {
      const n=r+t*stride;
      if(m.residues[n%m.q])next.push(n);
    }
    classes=next;stride*=m.q;
  }
  const kmax=Number((10n**17n-1n)/278460n), width=Math.floor(kmax/stride)+1;
  const words=masks.slice(5).map(({q,residues})=>{
    const mask=(1n<<BigInt(width))-1n;
    const count=Math.ceil(width/q), patternRepeat=((1n<<BigInt(count*q))-1n)/((1n<<BigInt(q))-1n);
    return {q,words:Array.from({length:q},(_,r)=>{
      let cycle=0n;
      for(let j=0;j<q;j++) if(residues[(r+(stride%q)*j)%q]) cycle|=1n<<BigInt(j);
      return (cycle*patternRepeat)&mask;
    })};
  });
  for(const base of classes) {
    const nmax=Math.floor((kmax-base)/stride);
    let b=(1n<<BigInt(nmax+1))-1n;
    for(const m of words){ b &= m.words[base%m.q]; if(!b)break; }
    while(b) {
      const lowest=b&-b;
      b^=lowest;
      const j=lowest.toString(2).length-1,k=base+j*stride,p=278460n*BigInt(k)+1n;
      leaf(k,p);
    }
  }
  if(cap>4 || classes.length!==77280)throw Error('row shape mismatch');
  return {families:familyList.length,groups:g,slots:m,total_prefix_progressions:classes.length,
    nonempty_screened_rows:rows.size,maximum_set_bits_per_screened_row:cap,
    packed_assignments_checked:tested,trivial_inputs:unassignedTrivial,
    distinct_assigned_families:owners.size,row_population_histogram:Object.fromEntries([0,1,2,3,4].map(z=>[z,z?[...rows.values()].filter(n=>n===z).length:classes.length-rows.size]))};
}

const [selected,complete]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));
console.log(JSON.stringify([auditPackedOwners(selected,10n**15n),auditPackedOwners(complete,1n)],null,2));
