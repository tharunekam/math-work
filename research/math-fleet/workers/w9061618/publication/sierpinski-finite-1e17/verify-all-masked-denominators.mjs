import {readFileSync} from 'node:fs';
function replayFiniteWindow(lean) {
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
      nonunit++;
      const fit=bank.find(({modulus,f})=>(278460*(k%modulus)+1+f)%modulus===0);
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
    masks:masks.length,families:bank.length,number_of_progressions:classes.length,index_stride:stride,
    bitmap_width:width,masked,nonunit,above_1e15:finite,smallest_nonunit:String(minCovered),
    minimum_above_1e15:String(earliest),maximum:String(latest),maximum_minimum_offset_in_stock_bank:maximumOffset,
    example_attaining_maximum:String(maxValue),minimum_offset_histogram:Object.fromEntries([...histogram].sort((a,b)=>a[0]-b[0]))};
}
console.log(JSON.stringify(replayFiniteWindow(readFileSync(process.argv[2], 'utf8')), null, 2));
