/** Search a nondegenerate contact type for integral, positive, distinct oblongs.
 * Every subtree is bounded by interval arithmetic and exact integer congruences.
 * The callback receives the original (unpermuted) positive-sign word.
 */
export function positiveOrientations(det, boundary, short, cap, sideCap, visit, maxNodes = Infinity) {
  const abs = x => x < 0n ? -x : x;
  const n = short.length;
  const q = det - boundary[n];
  if (!q || det <= 0n || n < 1) throw Error("nonpositive determinant or free outer side");
  const direction = q < 0n ? -1n : 1n, Q = abs(q), D = det * Q;
  const original = [boundary.slice(0,n).map(x => x*direction),
    ...short.map(a => a.slice(0,n).map((x,j) => direction*(q*x+a[n]*boundary[j])))];
  const domains = [[2n*Q,2n*BigInt(Math.floor(sideCap/2))*Q,2n*Q,0n],
    ...short.map(() => [3n*D,(2n*BigInt(cap)+1n)*D,2n*D,D])];
  function gcd(a,b) { while (b) [a,b]=[b,a%b];return abs(a); }
  const score = Array.from({length:n},(_,j) =>
    original.reduce((v,row,i)=>v+Number(abs(row[j]))/Math.max(1,Number(domains[i][1]-domains[i][0])),0));
  const perm = Array.from({length:n},(_,j)=>j).sort((i,j)=>score[j]-score[i]||i-j);
  const rows = original.map(a=>perm.map(j=>a[j]));
  const stages = Array.from({length:n+1},()=>[]);
  const safe = 2n**49n;
  for (let i=0;i<=n;i++) {
    const [lo,hi,step,residue]=domains[i];
    let size=0n,total=0n,g=0n;
    for (let k=n;k>=0;k--) {
      if (k<n) {const a=rows[i][k];size+=abs(a);total+=a;g=gcd(g,a);}
      if (size+abs(lo)+abs(hi)+step>safe) throw Error("use an exact BigInt search for this graph");
      const common=gcd(step,2n*g);
      stages[k].push([Number(lo-size),Number(hi+size),Number(common),Number((residue+total)%common)]);
    }
  }
  const col = perm.map((_,j)=>rows.map(a=>Number(a[j])));
  const sums = new Float64Array(n+1);
  const flags = perm.map(j=>1n<<BigInt(j));
  let nodes=0, integral=0, distinct=0, interrupted=false;
  function go(k,word) {
    if (nodes>=maxNodes) {interrupted=true;return;}
    nodes++;
    const box=stages[k];
    for(let i=0;i<=n;i++) {
      const v=sums[i], [min,max,g,mod]=box[i];
      if(v<min || v>max || (v-mod)%g!==0) return;
    }
    if(k===n) {
      integral++;
      const side=sums[0]/Number(Q), ids=Array.from(sums.slice(1),v=>(v/Number(D)-1)/2);
      if(new Set(ids).size!==n || ids.reduce((a,k)=>a+k*(k+1),0)!==side*side) return;
      distinct++;visit(word,side,ids);return;
    }
    const c=col[k];
    for(let i=0;i<=n;i++)sums[i]-=c[i];
    go(k+1,word);
    for(let i=0;i<=n;i++)sums[i]+=2*c[i];
    if(!interrupted)go(k+1,word|flags[k]);
    for(let i=0;i<=n;i++)sums[i]-=c[i];
  }
  go(0,0n);
  return {nodes,integral,distinct,interrupted};
}
