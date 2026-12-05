import { readFileSync } from 'node:fs';

function verifyComponentBound(record) {
 const {k,initial_primes:initial,period:M,sharp_diameter:D,admissible_witness:A}=record;
 let P=[];for(let p=3;p<=record.maximum_initial_cardinality;p+=2){if(P.every(q=>q*q>p||p%q!==0))P.push(p);}
 if(A[0]!==0||A.at(-1)!==D||A.some((x,i)=>i&&(!(x>A[i-1])||x-A[i-1]>k)))throw Error('bad extremal set');
 for(const p of P)if(p<=A.length){let bins=0n;for(const x of A)bins|=1n<<BigInt(x%p);if(bins===(1n<<BigInt(p))-1n)throw Error('witness not admissible');}
 let first=-1;for(let i=0;i<M;i++){let empty=true;for(let t=0;t<k;t++)empty&&=initial.some(p=>(i+t)%p===0);if(empty){first=i;break;}}
 if(first<0)throw Error('no cyclic cut');
 const i0=first+k,points=[];for(let j=i0;j<i0+M;j++)if(initial.every(p=>j%p))points.push(j);
 function pieces(row){
  const pieces=[];let cur=[];
  for(const x of row){if(cur.length&&x-cur.at(-1)>k){pieces.push(cur);cur=[];}cur.push(x);}
  if(cur.length)pieces.push(cur);return pieces;
 }
 const roots=pieces(points);
 const memo=new Set();let proofNodes=0,arms=0,terminals=0,largest=0;
 function visit(row){
  const D0=row.at(-1)-row[0];if(D0<=D){terminals++;return;}
  let f=0n,b=0n;for(const x of row){f|=1n<<BigInt(x-row[0]);b|=1n<<BigInt(row.at(-1)-x);}
  const key=f<b?f:b;if(memo.has(key))return;memo.add(key);
  let take=0;
  for(const p of P){if(p>row.length||p>record.largest_split_prime)break;let mask=0n;for(const x of row)mask|=1n<<BigInt(x%p);if(mask===(1n<<BigInt(p))-1n){take=p;break;}}
  if(!take)throw Error('admissible excess or missing proof prime at diameter '+D0);
  proofNodes++;largest=Math.max(largest,take);
  for(let r=0;r<take;r++){arms++;for(const child of pieces(row.filter(n=>n%take!==r)))visit(child);}
 }
 for(const root of roots)visit(root);
 return {k,roots:roots.length,upper_split_nodes:proofNodes,split_arms:arms,terminal_components:terminals,
  greatest_required_prime:Math.max(...initial,largest),witness_checked_odd_primes:P.filter(q=>q<=A.length).length};
}

const input = new URL('./diameters.json', import.meta.url);
const data = JSON.parse(readFileSync(input, 'utf8'));
process.stdout.write(JSON.stringify(data.map(verifyComponentBound), null, 2) + '\n');
