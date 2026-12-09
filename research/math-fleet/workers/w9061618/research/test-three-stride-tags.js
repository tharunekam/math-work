// Check both geometric width bounds on exact integer intervals and on genuine
// repeated mixed-radix sums built from prime residues and primitive roots.
function ensure(ok, message) { if (!ok) throw Error(message); }
function isPrime(n) {
  if (n < 2) return false;
  for (let d=2;d*d<=n;d++) if (n%d===0) return false;
  return true;
}
function digitMap(q) {
  for (let g=2;g<q;g++) {
    let x=1;
    const residues=new Set(), digits=new Map();
    for (let e=0;e<q-1;e++) { residues.add(x); x=x*g%q; }
    if (residues.size!==q-1) continue;
    x=1;
    for (let e=0;e<2*q;e++) { if (e>q) digits.set(x,e); x=x*g%q; }
    ensure(digits.size===q-1,'digit coverage');
    return digits;
  }
  throw Error('no primitive root');
}
const counts={active_volume_pairs:0,positive_deficit_pairs:0,off_diagonal_palette_edges:[],small_tag_comparisons:0,schedules:0,schedule_encodings:0,retained_original_labels:0,original_word_collisions:0,augmented_word_collisions:0,distinct_color_collisions:0,per_modulus:{}};
const color=x=>Math.floor(Math.log2(x**3))%3;
const labels=x=>Math.max(0,Math.floor(5*x/12)-1),deletions=x=>Math.max(0,Math.floor(5*x/12)-8);
const edges=Array.from({length:3},()=>[0,0,0]);
for(let X=24;X<=4096;X++)for(let Y=12;Y<=X;Y++){
  const L=labels(X)+labels(Y);
  if(Y+1>L)continue;counts.active_volume_pairs++;
  if(2*L<=X+deletions(X))continue;counts.positive_deficit_pairs++;
  const i=color(X),j=color(Y);
  ensure(i!==j && 2*Y**3<=X**3 && X**3<=8*Y**3,'unseparated hard row');
  edges[i][j]++;
}
counts.off_diagonal_palette_edges=edges;
const tag=(M,i,p)=>[1,M,M+1][i]*(p%M),radix=M=>2*M*M-1,pack=(M,i,p,w)=>radix(M)*w+tag(M,i,p);
for(let M=1;M<=128;M++)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
  const seen=new Set();
  for(let a=0;a<M;a++)for(let b=0;b<M;b++){
    const t=tag(M,i,a)+tag(M,j,b);
    ensure(t<radix(M)&&!seen.has(t),'lost residue at distinct colors');seen.add(t);
    counts.small_tag_comparisons++;
  }
  ensure(seen.size===M*M && radix(M)+1===2*M*M,'cardinality lower bound');
}
const product=xs=>xs.reduce((a,b)=>a*b,1);
for(const mod of [[3,5,7],[3,7,11],[5,7,11],[5,11,13],[7,11,13]])
 for(const caps of [[31,67,109],[43,83,137],[47,97,163]]){
  const levels=[[],[],[]],words=new Map(),buckets=new Map(),digits=mod.map(digitMap);
  const height=p=>caps.findIndex(A=>p<=A);
  for(let p=2;p<=caps[2];p++)if(p>Math.max(...mod)&&isPrime(p)){
    const k=height(p);let place=1,v=0;
    for(let i=0;i<=k;i++){v+=place*digits[i].get(p%mod[i]);place*=4*mod[i];}
    words.set(p,v);levels[k].push(p);
  }
  for(const [a,u] of words)for(const [b,v] of words){
    if(height(b)>height(a))continue;
    const z=u+v;if(!buckets.has(z))buckets.set(z,[]);buckets.get(z).push([a,b]);
  }
  const volumes=mod.map((_,j)=>Math.floor(Math.log2(product(mod.slice(0,j+1)))));
  const colorOf=p=>color(volumes[height(p)]);
  const collisions=[];
  for(const pairs of buckets.values())for(const [a,b] of pairs)for(const [c,d] of pairs){
    const [u,v,x,y]=[a,b,c,d].map(p=>words.get(p));
    if((u===x&&v===y)||(u===y&&v===x))continue;
    ensure(height(a)===height(c)&&height(b)===height(d),'original heights');
    collisions.push([a,b,c,d]);
  }
  counts.original_word_collisions+=collisions.length;counts.schedules++;
  for(const M of [2,4,5,7,8,10,16,32,64,256]){
    const row=counts.per_modulus[M]||{labels:0,surviving_tuples:0,separated_tuples:0};
    counts.per_modulus[M]=row;
    const packed=new Map([...words].map(([p,w])=>[p,pack(M,colorOf(p),p,w)]));
    for(const [p,w] of words){
      const z=packed.get(p);ensure(Math.floor(z/radix(M))===w && Number.isSafeInteger(2*z),'packing');
    }
    counts.schedule_encodings++;counts.retained_original_labels+=words.size;row.labels+=words.size;
    for(const [a,b,c,d] of collisions){
      const same=packed.get(a)+packed.get(b)===packed.get(c)+packed.get(d);
      if(!same)continue;
      row.surviving_tuples++;counts.augmented_word_collisions++;
      if(colorOf(a)!==colorOf(b)){
        ensure(a%M===c%M && b%M===d%M,'failed separated row');
        row.separated_tuples++;counts.distinct_color_collisions++;
      }
    }
    const augmentedBuckets=new Map();
    for(const [a,va] of packed)for(const [b,vb] of packed){
      if(height(a)<height(b))continue;
      const key=va+vb,old=words.get(a)+words.get(b);
      if(augmentedBuckets.has(key))ensure(augmentedBuckets.get(key)===old,'new original sum');
      else augmentedBuckets.set(key,old);
    }
  }
}
ensure(counts.positive_deficit_pairs>0 && counts.original_word_collisions===5566,'coverage');
console.log(JSON.stringify(counts));
