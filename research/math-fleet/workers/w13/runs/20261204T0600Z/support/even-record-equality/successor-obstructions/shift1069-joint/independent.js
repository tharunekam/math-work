function run() {
  const K = 1008n;
  const cube = [];
  // Independent enumeration of the possible parameter squares, not divisors d.
  for (let P = 1n; P <= K+2n; P++) {
    const value = K*P*P-1n;
    let l=0n, h=K+1n;
    while (h-l>1n) { const m=(l+h)/2n; if (m*m*m<=value) l=m; else h=m; }
    if (l*l*l===value && K%(l+1n)===0n) cube.push(Number(l+1n));
  }
  if (cube.length) throw Error('cube');
  // Enumerate ordered factor triples by exact product, independent of Python's bounds.
  function profiles(max,min1,min2,min3) {
    let out=[];
    for(let t=1;t<=max;t++) for(let i=min1;i<=t;i++) if(t%i===0)
      for(let j=min2;j<=t/i;j++) if((t/i)%j===0 && t/i/j>=min3) out.push([i,j,t/i/j]);
    return out;
  }
  const small=profiles(20,2,2,2).map(([i,j,k])=>[i-1,j-1,k-2]);
  const large=profiles(1150,2,2,2).map(([i,j,k])=>[i-1,j-1,k-1]);
  let old=0, oldfree=0;
  for (const [a,b,c] of small) for (const [x,y,z] of large) if(Math.min(a,x)===1&&(c===0||z===1)) {old++;if(c===0&&z===1)oldfree++;}
  if(small.length!==13||large.length!==13614||old!==75494) throw Error('old');
  const next=profiles(267,2,1,1).map(([i,j,k])=>[i-2,j-1,k-1]);
  const counts=Array.from({length:8},()=>0);
  let joint=0;
  for (const [a,b,c] of next) {const t=(a+2)*(b+1)*(c+1);counts[4*Number(b>0)+2*Number(a>0)+Number(t>=134)]++;joint+=a>0?oldfree:old;}
  const forms=p=>{p=BigInt(p);let z=p*p,y=504n*z+1n,n=452n*y*y+52n;return [p,y,252n*z+1n,336n*z+1n,1008n*z+1n,12n*p-1n,12n*p+1n,1008n*z+11n,n-1n,n-3n,1008n*z-1n,1008n*z+5n];};
  const roots=[[2,1,[]],[3,1,[9]],[5,2,[3,6]],[5,3,[3,5]],[7,1,[]],[7,3,[5]],[7,4,[6]],[11,3,[3]],[11,5,[4]],[13,3,[1]],[17,1,[]],[17,4,[11]],[19,1,[10]],[19,2,[]],[23,3,[]],[113,1,[]],[113,5,[10]],[113,38,[4]],[113,66,[5]],[113,47,[6]],[113,8,[7]]];
  for(const [q,p,z] of roots) {const found=forms(p).flatMap((f,i)=>f%BigInt(q)===0n?[i]:[]);if(JSON.stringify(found)!==JSON.stringify(z))throw Error('root');}
  if(forms(3)[1]%13n!==0n||forms(3)[1]%169n===0n||forms(1)[9]%3n!==0n||forms(1)[9]%9n===0n)throw Error('exact');
  for(const [q,p] of [[17,4],[19,1],[113,5]])if((2016*p)%q===0)throw Error('derivative');
  // Residue tests by exhaustive cube and square residues rather than prelisted sets.
  const powerResidues=(m,k)=>[...new Set(Array.from({length:m},(_,i)=>Number(BigInt(i)**BigInt(k)%BigInt(m))))];
  const sq8=powerResidues(8,2),cu9=powerResidues(9,3),cu7=powerResidues(7,3);
  if(sq8.some(z=>z===5||z===7||3*z%8===7))throw Error('square');
  for(let a=0;a<6;a++)if(cu9.some(z=>Number(113n**BigInt(a)*BigInt(z)%9n)===8)!==(a%3===0))throw Error('cube113');
  for(let c=0;c<6;c++)if(cu7.some(z=>Number(19n**BigInt(c)*BigInt(z)%7n)===6)!==(c%3===0))throw Error('cube19');
  if(cu9.some(z=>z===5||8*z%9===5))throw Error('cube17');
  function quartic(q,a,b) {let mod=z=>((z%q)+q)%q;for(let x=0;x<q;x++)if(mod(x**4+a*x*x+b)===0)return false;for(let u=0;u<q;u++)for(let v=0;v<q;v++) {let w=mod(a+u*u-v);if(mod(u*(w-v))===0&&mod(v*w)===b)return false;}return true;}
  if(!quartic(19,4,10)||!quartic(5,3,3))throw Error('irreducibility');
  return {by_branch_extra113_prime_forced:counts.map((n,i)=>[i>>2,(i>>1)&1,i&1,n]),compatible_joint:joint,cube_candidates:cube,excluded_joint:next.length*old-joint,new_profiles:next.length,old_pairs:old,old_pairs_no_extra_113:oldfree,raw_joint:next.length*old,root_checks:roots.length};
}
console.log(JSON.stringify(run()));
