import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function canonicalSurvivors(parentSource, bound, exclusiveLower, wheelPrimes=[19,23,29,43,47]) {
  const stride = 278460n;
  const moduli = parentSource.slice(parentSource.lastIndexOf('def H2 : Prop :='))
    .match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s);
  if (!moduli || bound < 1n) throw Error('Canonical H2 mask list or bound missing');
  const kLast = Number((bound-1n)/stride);
  if (!Number.isSafeInteger(kLast)) throw Error('Index exceeds exact integer arithmetic');
  const tests = Array.from(moduli[0].matchAll(/\((\d+),(\d+)\)/g), row => {
    const q = Number(row[1]), m = BigInt(row[2]);
    const allowed = Uint8Array.from({length:q}, (_,k) =>
      Number((m >> ((stride*BigInt(k)+1n)%BigInt(q))) & 1n));
    return {q,allowed,hits:allowed.reduce((a,b)=>a+b,0)};
  });
  if(tests.length!==25 || new Set(tests.map(e=>e.q)).size!==25) throw Error('Unexpected extended mask list');
  let wheel=[0], period=1;
  for(const q of wheelPrimes) {
    const {allowed}=tests.find(t=>t.q===q), next=[];
    for(const r of wheel) for(let a=r;a<period*q;a+=period) if(allowed[a%q]) next.push(a);
    wheel=next; period*=q;
  }
  const tail=tests.filter(t=>!wheelPrimes.includes(t.q)).sort((a,b)=>a.hits/a.q-b.hits/b.q);
  const firstBand = Math.floor(Number(exclusiveLower/stride)/period);
  const bands=Math.floor(kLast/period)-firstBand+1, cap=(1n<<BigInt(bands))-1n;
  // For a fixed wheel residue r, bit t represents k=r+(firstBand+t)*period.
  // Each remaining congruence has period q in t. Repeat its q-bit block exactly.
  for(const test of tail) {
    const {q,allowed}=test, copies=Math.ceil(bands/q);
    const rep=((1n<<BigInt(copies*q))-1n)/((1n<<BigInt(q))-1n);
    test.band=Array.from({length:q},(_,r)=>{
      let pattern=0n;
      for(let t=0;t<q;t++) if(allowed[(r+(period%q)*t)%q]) pattern|=1n<<BigInt(t);
      return pattern*rep & cap;
    });
  }
  const indices=[];
  for(const r of wheel) {
    let bits=cap;
    for(const rule of tail) {
      bits &= rule.band[(r+(firstBand%rule.q)*(period%rule.q))%rule.q];
      if(bits===0n) break;
    }
    while(bits!==0n) {
      const low=bits&(-bits), bit=low.toString(2).length-1;
      const k=r+period*(firstBand+bit);
      if(k<=kLast && stride*BigInt(k)+1n>exclusiveLower) indices.push(k);
      bits^=low;
    }
  }
  indices.sort((a,b)=>a-b);
  for(let i=1;i<indices.length;i++) if(indices[i]<=indices[i-1]) throw Error('Overlapping wheel rows');
  return {indices,metadata:{bound:String(bound),stride:String(stride),indicesInFullInterval:kLast+1,canonicalMasks:tests.length,wheelPrimes,period,wheelResidues:wheel.length,bands,survivors:indices.length}};
}



function checkWeightedOrdered(p, row) {
  const [a,d,f]=row.map(BigInt), m=5n*a*d, t=5n*a*a*d+1n;
  if (!(a>0n && d>0n && f>0n && t%f===0n && (p+f)%m===0n)) throw Error('Bad Type-I factorization for '+p);
  const e=t/f,v=(p+f)/m,h=v*e-a,x=a*v*d,y=h*v*d,z=a*h*d*p;
  if (!(0n<x && x<y && y<z && 5n*x*y*z===p*(x*y+x*z+y*z) &&
      p<5n*x && 5n*x<=3n*p && x%a===0n && x%v===0n && 5n*x-p===f && v+p*a===f*h))
    throw Error('Ordered Egyptian or weighted-divisor identity failed for '+p);
}

function parseScreens(source,certs){
  const Q=Number(source.match(/^def width : ℕ := (\d+)$/m)[1]),width=BigInt(Q),S=32151401n;
  return certs.map(cert=>{
    const q=cert.period,QB=BigInt(q),pat=source.match(new RegExp('private def screen'+q+' : BasisPattern := ⟨'+q+',SierpinskiResidueFamilies.mask'+q+',([0-9]+),\\n  \\(([0-9]+) \\* \\(\\(2\\^([0-9]+)-1\\) / \\(2\\^'+q+'-1\\)\\)\\) % 2\\^([0-9]+)⟩'));
    if(!pat)throw Error('Missing emitted basis '+q);
    const maskPat=source.match(new RegExp('def mask'+q+' : ℕ := (0x[0-9a-f]+)'));
    if(!maskPat||maskPat[1]!==cert.mask)throw Error('Mask mismatch');
    const [inv,seed,bits,nbits]=pat.slice(1).map(BigInt),mask=BigInt(cert.mask);
    if(S*inv%QB!==1n||bits%QB!==0n||nbits!==width+QB||bits<nbits)throw Error('Invalid periodic construction');
    const basis=seed*(((1n<<bits)-1n)/((1n<<QB)-1n))% (1n<<nbits);
    if(basis>>QB!==basis%(1n<<width))throw Error('Invalid upper period');
    const cell=Uint8Array.from({length:q},(_,j)=>{const bit=Number((basis>>BigInt(j))&1n),goal=Number((mask>>(S*BigInt(j)%QB))&1n);if(bit!==goal)throw Error('Invalid basis bit');return bit});
    const owner=Array.from({length:q},(_,r)=>cert.coefficients.find(([a,d,f])=>(278460*q)%(5*a*d)===0&&(278460*r+1+f)%(5*a*d)===0));
    return {q,inv:Number(inv),cell,owner};
  });
}
function verifyEmittedShard(parent,source,bank,certs,expected,i,sha){
  const S=32151401,step=10n**17n,tests=parseScreens(source,certs),indices=canonicalSurvivors(parent,BigInt(i+1)*step,BigInt(i)*step).indices;
  if(sha(indices.join('\n')+'\n')!==expected.orderedHashes[i])throw Error('Canonical survivor enumeration drift');
  const rows=bank.map(t=>[5*t[0]*t[1],t[2],t]),counts=[0,0,0,0];
  for(const k of indices){
    const j0=k%S,t=Math.floor(k/S),p=278460n*BigInt(k)+1n;
    let hit=null,group=0;
    for(const e of tests){
      const shift=(e.inv*(j0%e.q))%e.q,pass=e.cell[(shift+t)%e.q],owner=e.owner[k%e.q];
      if(pass===Number(Boolean(owner)))throw Error('Emitted bitmap disagrees with the absolute residue');
      if(!pass){hit=owner;break}group++;
    }
    counts[group]++;
    if(!k){if(hit)throw Error('Unit screened unexpectedly');continue}
    if(!hit){for(const [m,f,row] of rows)if(((k%m)*(278460%m)+1+f)%m===0){hit=row;break}}
    if(!hit)throw Error('Missing actual divisor');checkWeightedOrdered(p,hit);
  }
  return counts;
}
function allEmittedRows(source){
  const nums=key=>source.match(new RegExp('^def '+key+' : ℕ := ([0-9]+)$','m'))[1];
  const width=BigInt(nums('width')),bound=BigInt(nums('bound')),M=Number(nums('stride')),widthCap=(1n<<width)-1n;
  const basis=new Map();
  const reg=/^(?:private )?def (pat|screen)(\d+) : BasisPattern := ⟨(\d+),([^,]+),(\d+),\n  \((\d+) \* \(\(2\^(\d+)-1\) \/ \(2\^(\d+)-1\)\)\) % 2\^(\d+)⟩$/gm;
  for(const m of source.matchAll(reg)){
    const [_,kind,name,qText,maskName,invText,seedText,repetitions,divisor,nbits]=m, q=Number(qText), inv=Number(invText);
    if(name!==qText||qText!==divisor)throw Error('Mislabelled basis');
    const mask=BigInt(kind==='pat'?maskName:source.match(new RegExp('def mask'+q+' : ℕ := (0x[0-9a-f]+)'))[1]);
    const step=BigInt(kind==='pat'?M:M/278460),QB=BigInt(q),seed=BigInt(seedText);
    if(step*BigInt(inv)%QB!==1n||BigInt(nbits)!==width+QB)throw Error('Shift');
    for(let j=0n;j<QB;j++)if(((seed>>j)&1n)!==((mask>>(step*j%QB))&1n))throw Error('Basis low bits');
    const full=seed*(((1n<<BigInt(repetitions))-1n)/((1n<<QB)-1n))% (1n<<BigInt(nbits));
    if((full>>QB)!==full% (1n<<width))throw Error('Period');
    basis.set(kind+q,{q,inv,full});
  }
  if(basis.size!==23)throw Error('Expected 23 emitted patterns');
  const table=source.match(/^def tables : List BasisPattern := \[([^\]]+)\]/m)[1].split(',').map(n=>basis.get(n)),screen=source.match(/^private def screens : List BasisPattern := \[([^\]]+)\]/m)[1].split(',').map(n=>basis.get(n));
  for(let i=0;i<table.length;i++)if(i<8)table[i].shifted=Array.from({length:table[i].q},(_,t)=>(table[i].full>>BigInt(t))&widthCap);
  const parts=Array.from(source.matchAll(/^private def residuesPart(\d+) : List ℕ := \[([^\]]+)\]$/gm),m=>({id:+m[1],rows:m[2].split(/\s*,\s*/).map(Number)}));
  const head=Array.from(source.match(/^def headMasks : List .*? := (.*)$/m)[1].matchAll(/\((\d+),(\d+)\)/g),m=>[+m[1],BigInt(m[2])]);
  const expand=(rows,mod,[q,mask])=>rows.flatMap(r=>{const out=[];for(let i=0;i<q;i++){const val=r+mod*i;if((mask>>BigInt(val%q))&1n)out.push(val)}return out});
  let listed=[1],L=278460;for(const mask of head.slice(0,3)){listed=expand(listed,L,mask);L*=mask[0]}
  const flat=parts.flatMap(p=>p.rows);if(listed.length!==flat.length||listed.sort((a,b)=>a-b).some((v,i)=>v!==flat[i]))throw Error('Wrong 120-way prefix');
  const partsFinal=parts.map(({id,rows})=>{let mod=L;for(const rule of head.slice(3)){rows=expand(rows,mod,rule);mod*=rule[0]}if(mod!==M)throw Error('stride');return rows});
  return {bound,width,widthCap,M,table,screen,partsFinal};
}
function readEmittedPart(parsed,i,output){
  const {bound,width,widthCap,M,table,screen,partsFinal}=parsed;let positions=0,maxRow=0,nonempty=0;const S=M/278460;
  for(const r of partsFinal[i]){
    let bits=(1n<<((bound-BigInt(r))/BigInt(M)+1n))-1n;
    for(const pat of table){const shift=(r%pat.q)*pat.inv%pat.q;bits&=pat.shifted?pat.shifted[shift]:pat.full>>BigInt(shift);if(!bits)break}
    const j0=(r-1)/278460;if(!Number.isSafeInteger(j0)||j0<0)throw Error('unexpected class');
    for(const pat of screen){if(!bits)break;const shift=(j0%pat.q)*pat.inv%pat.q;bits&=pat.full>>BigInt(shift)}
    const hex=bits.toString(16);let group=0;
    for(const m of hex.matchAll(/[1-9a-f]/g)){
      const v=parseInt(m[0],16),at=4*(hex.length-1-m.index);
      for(let d=0;d<4;d++)if(v&(1<<d)){
        const k=j0+S*(at+d),p=278460n*BigInt(k)+1n;
        const shard=Number((p-1n)/(10n**17n));if(shard<0||shard>=100)throw Error('outside bound');
        output[shard].push(k);group++;
      }
    }
    if(group)nonempty++;maxRow=Math.max(maxRow,group);positions+=group;
  }
  return {part:i,rows:partsFinal[i].length,nonempty,positions,maxRow};
}
const [proofFile,parentFile,bankFile,certFile,summaryFile,outputFile]=process.argv.slice(2);
if(!outputFile)throw Error('node replay-emitted.mjs RangeNineteenPrefilter.lean R2.lean families-1e19.json residues.json arithmetic-completion.json out.json');
const source=readFileSync(proofFile,'utf8'),parent=readFileSync(parentFile,'utf8'),bank=JSON.parse(readFileSync(bankFile,'utf8')),cert=JSON.parse(readFileSync(certFile,'utf8')),summary=JSON.parse(readFileSync(summaryFile,'utf8'));
const hash=x=>createHash('sha256').update(x).digest('hex');
if(hash(source)!=='0985749624eb237b494c0af611470aa89ddafdb5941e7bd1871c41c1f7409dd4'||hash(parent)!=='fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544')throw Error('Source hash');
const parsed=allEmittedRows(source),byShard=Array.from({length:100},()=>[]),parts=parsed.partsFinal.map((_,i)=>readEmittedPart(parsed,i,byShard));
const limits=cert.map(s=>Uint8Array.from({length:s.period},(_,i)=>Number((BigInt(s.mask)>>BigInt(i))&1n)));
const hashes=[],tallies=[];for(let i=0;i<100;i++){
  const threshold=10n**17n, target=canonicalSurvivors(parent,BigInt(i+1)*threshold,BigInt(i)*threshold).indices.filter(k=>cert.every((s,j)=>limits[j][k%s.period]));
  const actual=byShard[i].sort((x,y)=>x-y);if(actual.length!==target.length||target.some((k,j)=>k!==actual[j]))throw Error('Independently enumerated bitmap mismatch '+i);
  hashes.push(hash(actual.join('\n')+'\n'));tallies.push(verifyEmittedShard(parent,source,bank,cert,summary,i,hash));
}
const totals=tallies.reduce((a,r)=>a.map((n,i)=>n+r[i]),[0,0,0,0]),result={sourceSHA256:hash(source),rows:parts.reduce((n,p)=>n+p.rows,0),occupiedRows:parts.reduce((n,p)=>n+p.nonempty,0),remainingPositionsIncludingUnit:parts.reduce((n,p)=>n+p.positions,0),maximumRemainingPerRow:Math.max(...parts.map(p=>p.maxRow)),partitions:parts,orderedResidualIndexDigests:hashes,allWeightedWitnessCounts:totals};
writeFileSync(outputFile,JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify({...result,partitions:undefined,orderedResidualIndexDigests:undefined}));
