function sharpComponents(k, initialPrimes) {
 const M=initialPrimes.reduce((x,p)=>x*p,1);
 const allowed=Array.from({length:M},(_,i)=>i).filter(n=>initialPrimes.every(p=>n%p));
 const cut=allowed.findIndex((x,i)=>(i+1<allowed.length?allowed[i+1]:M+allowed[0])-x>k);
 if(cut<0)throw Error('no component boundary');
 function components(numbers){
  const out=[];let current=[];
  for(const n of numbers){if(current.length && n-current.at(-1)>k){out.push(current);current=[];}current.push(n);}
  if(current.length)out.push(current);return out;
 }
 function normalize(c){
  const a=c.map(n=>n-c[0]),b=a.map(n=>a.at(-1)-n).reverse();
  for(let i=0;i<a.length;i++){if(a[i]<b[i])return a;if(a[i]>b[i])return b;}return a;
 }
 const ordered=allowed.slice(cut+1).concat(allowed.slice(0,cut+1).map(n=>n+M));
 const roots=components(ordered).map(normalize).sort((a,b)=>b.at(-1)-a.at(-1));
 const max = Math.max(...roots.map(c=>c.length));
 const odd=[];for(let i=3;i<=max;i+=2)if(!initialPrimes.includes(i)&&odd.concat(initialPrimes).every(q=>i===q||i%q!==0))odd.push(i);
 const seen=new Set();let best=-1,witness=[],nodes=0,split=0,pruned=0,maxQ=0;
 function dfs(c){
  if(c.at(-1)<=best){pruned++;return;}
  const key=c.join(',');if(seen.has(key))return;seen.add(key);nodes++;
  let bad=0;for(const p of odd){if(p>c.length)break;if(new Set(c.map(n=>n%p)).size===p){bad=p;break;}}
  if(!bad){best=c.at(-1);witness=c;return;}
  split++;maxQ=Math.max(maxQ,bad);
  const children=[];
  for(let r=0;r<bad;r++)for(const child of components(c.filter(n=>n%bad!==r)))children.push(normalize(child));
  children.sort((a,b)=>b.at(-1)-a.at(-1)||a.length-b.length);
  for(const t of children)dfs(t);
 }
 for(const c of roots)dfs(c);
 if(!witness.length)throw Error('empty');
 const killed=initialPrimes.concat(odd).filter(p=>p<=witness.length&&new Set(witness.map(i=>i%p)).size===p);
 if(killed.length)throw Error('not admissible');
 return {k,initial_primes:initialPrimes,period:M,initial_components:roots.length,
   maximum_initial_cardinality:max,upper_diameter:roots[0].at(-1),sharp_diameter:best,admissible_witness:witness,
   examined_shapes:nodes,splits:split,bounded_shapes:pruned,largest_split_prime:maxQ};
}

const instances = [[1,[3]],[2,[3,5]],[3,[3,5,7]],[4,[3,5,7]],[5,[3,5,7,11]],[6,[3,5,7,11]],[7,[3,5,7,11,13]],[8,[3,5,7,11,13]],[9,[3,5,7,11,13]],[10,[3,5,7,11,13]]];
const result = instances.map(([k, primes]) => sharpComponents(k, primes));
process.stdout.write(JSON.stringify(result, null, 2) + '\n');
