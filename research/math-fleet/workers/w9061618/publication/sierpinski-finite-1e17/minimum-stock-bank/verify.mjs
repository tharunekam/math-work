import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function replayFiniteWindow(lean, certificate) {
  const maskText=lean.match(/def masks : List \(ℕ × ℕ\) := \[([^\]]+)\]/)[1];
  const bankText=lean.match(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[([\s\S]*?)\]/)[1];
  const masks=[...maskText.matchAll(/\((\d+),(\d+)\)/g)].map(([,qText,bitText])=>{
    const q=Number(qText), bits=BigInt(bitText);
    const residues=Array.from({length:q},(_,r)=>Number(bits>>BigInt((278460*r+1)%q)&1n));
    return {q,residues};
  });
  const bank=[...bankText.matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>{
    const [a,d,f]=m.slice(1).map(Number), modulus=5*a*d;
    if(!(a>0&&d>0&&f>0&&(5*a*a*d+1)%f===0&&Number.isSafeInteger(modulus*278460+f+1)))
      throw Error("bad or unrepresentable family");
    return {a,d,f,modulus};
  }).sort((a,b)=>a.f-b.f);
  if(masks.length!==25 || bank.length!==859)throw Error("source shape");
  const selected=new Set(certificate.selected.map(row=>row.join(',')));
  const candidates=bank.filter(({a,d,f})=>selected.has([a,d,f].join(',')));
  if(selected.size!==certificate.family_count||candidates.length!==selected.size||certificate.selected.length!==selected.size)
    throw Error("unknown or repeated selected triple");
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
  let masked=0,nonunit=0,finite=0,earliest=null,latest=null,maximumOffset=0,maxValue=null;
  let minCovered=null;
  const histogram=new Map();
  for(const base of classes) {
    const nmax=Math.floor((kmax-base)/stride);
    let b=(1n<<BigInt(nmax+1))-1n;
    for(const m of words){ b &= m.words[base%m.q]; if(!b)break; }
    while(b) {
      const lowest=b&-b;
      b^=lowest;
      const j=lowest.toString(2).length-1,k=base+j*stride,p=278460n*BigInt(k)+1n;
      masked++;
      if(p===1n)continue;
      if(p<=BigInt(certificate.interval_min_exclusive))continue;
      nonunit++;
      const fit=candidates.find(({modulus,f})=>(278460*(k%modulus)+1+f)%modulus===0);
      if(!fit)throw Error('uncovered integer '+p);
      const {a,d,f}=Object.fromEntries(Object.entries(fit).map(([k,v])=>[k,BigInt(v)]));
      const v=(p+f)/(5n*a*d),e=(5n*a*a*d+1n)/f,h=v*e-a;
      const x=a*v*d,y=h*v*d,z=a*h*d*p;
      if(!(0n<x&&x<y&&y<z&&5n*x*y*z===p*(x*y+x*z+y*z)&&p<5n*x&&5n*x<=3n*p&&
        x%v===0n&&x%a===0n&&(v+p*a)%f===0n&&5n*x-p===f))throw Error('bad Egyptian fraction: '+p);
      if(minCovered===null||p<minCovered)minCovered=p;
      histogram.set(fit.f,(histogram.get(fit.f)||0)+1);
      if(fit.f>maximumOffset){maximumOffset=fit.f;maxValue=p;}
      if(p>10n**15n){
        finite++;
        if(earliest===null||p<earliest)earliest=p;
        if(latest===null||p>latest)latest=p;
      }
    }
  }
  return {proof_git_blob:'4ad8376080b3ef3fe8676209c38dd35a551238f7',interval_limit:'100000000000000000',
    masks:masks.length,original_families:bank.length,selected_families:candidates.length,number_of_progressions:classes.length,index_stride:stride,
    bitmap_width:width,masked,nonunit,above_1e15:finite,smallest_nonunit:String(minCovered),
    minimum_above_1e15:String(earliest),maximum:String(latest),maximum_minimum_offset_in_selected_bank:maximumOffset,
    example_attaining_maximum:String(maxValue),minimum_offset_histogram:Object.fromEntries([...histogram].sort((a,b)=>a[0]-b[0]))};
}
function verifyLowerBound(lean, cert) {
  const bankRows=lean.match(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[([\s\S]*?)\]/)[1];
  const bank=[...bankRows.matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>m.slice(1).map(BigInt));
  const maskRows=lean.match(/def masks : List \(ℕ × ℕ\) := \[([^\]]+)\]/)[1];
  const masks=[...maskRows.matchAll(/\((\d+),(\d+)\)/g)].map(m=>m.slice(1).map(BigInt));
  const used=new Set(), min=BigInt(cert.interval_min_exclusive), max=BigInt(cert.interval_max_inclusive);
  const sizes={};
  if(![1n,10n**15n].includes(min)||max!==10n**17n||masks.length!==25||
     new Set(cert.disjoint_inputs).size!==cert.disjoint_inputs.length||bank.length!==cert.original_size||
     cert.disjoint_inputs.length!==cert.selected.length||cert.selected.length!==cert.family_count)throw Error("certificate shape");
  for(const entry of cert.disjoint_inputs) {
    const p=BigInt(entry);
    if(!(min<p&&p<=max&&p%278460n===1n&&masks.every(([q,bits])=>Boolean(bits>>(p%q)&1n))))
      throw Error("ineligible lower-bound input "+entry);
    const fits=[];
    for(let i=0;i<bank.length;i++) {
      const [a,d,f]=bank[i];
      if((5n*a*a*d+1n)%f===0n&&(p+f)%(5n*a*d)===0n)fits.push(i);
    }
    if(!fits.length||fits.some(i=>used.has(i)))throw Error("empty or overlapping choice set: "+entry);
    fits.forEach(i=>used.add(i));
    sizes[fits.length]=(sizes[fits.length]||0)+1;
  }
  return {distinct_required_inputs:cert.disjoint_inputs.length,pairwise_disjoint_choice_sets:true,
    original_families_in_these_sets:used.size,witnesses_by_number_of_choices:sizes};
}
const source=readFileSync(process.argv[2]);
if(createHash('sha256').update(source).digest('hex')!=='71b8b751a46f8e9ff47c220f9d437c0dc80d884ff54eee749eac07fabb5e4988')throw Error('incorrect stock Lean source');
const lean=source.toString('utf8'), certificate=JSON.parse(readFileSync(process.argv[3], 'utf8'));
console.log(JSON.stringify({coverage:replayFiniteWindow(lean,certificate),lower_bound:verifyLowerBound(lean,certificate)},null,2));
