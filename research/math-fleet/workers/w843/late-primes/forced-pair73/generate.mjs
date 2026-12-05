// Reproduce both integer dual certificates with Node 18 or later.
import { writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

function weightedLeaf(sites,free,excluded) {
  const groups=free.map(p=>{
    const b=Array.from({length:p},()=>[]);
    for(let j=0;j<sites.length;j++) b[sites[j]%p].push(j);
    return b.filter((row,r)=>row.length && !excluded.some(([q,s])=>p===q && r===s));
  });
  function cert(w) {
    let weight=w.reduce((a,b)=>a+b,0),cap=0;
    for(const b of groups) {
      let best=0;
      for(const row of b) {let n=0;for(const j of row)n+=w[j];best=Math.max(best,n);}
      cap+=best;
    }
    if(weight<=cap) return null;
    function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
    const d=w.reduce(gcd,0);
    return {type:'weights',sites:sites.flatMap((s,j)=>w[j]?[[s,w[j]/d]]:[])};
  }
  const immediate=cert(sites.map(()=>1)); if(immediate||!sites.length) return immediate;
  // Maximize t, subject to one unit of mass per prime and at least t
  // fractional coverage at every site. Negative reduced costs of its
  // site slacks give candidate dual weights, independently checked above.
  const coords=groups.flatMap((b,i)=>b.map(row=>({i,row})));
  const n=1+coords.length,m=sites.length+free.length;
  const tab=Array.from({length:m},()=>new Float64Array(n+1));
  const costs=new Float64Array(n+1);costs[0]=1;
  const B=Array.from({length:m},(_,i)=>n+i),N=Array.from({length:n},(_,i)=>i);
  for(let j=0;j<sites.length;j++)tab[j][0]=1;
  for(let i=0;i<free.length;i++)tab[sites.length+i][n]=1;
  coords.forEach(({i,row},j)=>{
    for(const site of row) tab[site][j+1]=-1;
    tab[sites.length+i][j+1]=1;
  });
  const eps=1e-8;let degenerate=0;
  for(let iter=0;iter<20000;iter++) {
    let s=-1;
    for(let j=0;j<n;j++) if(costs[j]>eps && (s<0 ||
        (degenerate>2*m ? N[j]<N[s] : costs[j]>costs[s]+eps ||
         (Math.abs(costs[j]-costs[s])<=eps&&N[j]<N[s]))))s=j;
    if(s<0) {
      if(costs[n]>=1-1e-7)return null;
      const w=Array(sites.length).fill(0);
      for(let j=0;j<n;j++) if(N[j]>=n&&N[j]<n+sites.length)w[N[j]-n]=Math.max(0,-costs[j]);
      for(let scale=1;scale<=512;scale++) {const v=cert(w.map(x=>Math.round(x*scale)));if(v)return v;}
      for(const scale of [1024,4096,16384,65536,1e6]) {const v=cert(w.map(x=>Math.round(x*scale)));if(v)return v;}
      return null;
    }
    let r=-1,small=Infinity;
    for(let i=0;i<m;i++) if(tab[i][s]>eps) {
      const ratio=tab[i][n]/tab[i][s];
      if(r<0||ratio<small-eps||(Math.abs(ratio-small)<=eps&&B[i]<B[r])) {r=i;small=ratio;}
    }
    if(r<0)return null;
    if(small<=eps)degenerate++;else degenerate=0;
    const row=tab[r],inv=1/row[s],alpha=costs[s];
    for(let j=0;j<=n;j++)if(j!==s)row[j]*=inv;
    row[s]=inv;
    for(let i=0;i<m;i++) if(i!==r) {
      const t=tab[i],coef=t[s]; if(Math.abs(coef)<1e-13){t[s]=0;continue;}
      for(let j=0;j<=n;j++)if(j!==s)t[j]-=coef*row[j];
      t[s]=-coef*inv;
    }
    for(let j=0;j<n;j++)if(j!==s)costs[j]-=alpha*row[j];
    costs[s]=-alpha*inv;costs[n]+=alpha*row[n];
    [N[s],B[r]]=[B[r],N[s]];
  }
  return null;
}

function profiles(primes, length, parities, excluded) {
  const all = Array.from({length}, (_, i) => i + 1);
  function branch(sites, free) {
    const leaf = weightedLeaf(sites, free, excluded);
    if (leaf) return leaf;
    if (free.length === 0) throw Error("encountered an actual cover");
    const [p, ...remaining] = free;
    return {prime: p, children: Array.from({length: p}, (_, r) =>
      branch(sites.filter(n => n % p !== r), remaining))};
  }
  const out = [];
  for (const a of parities) for (let b = 0; b < 3; b++) for (let c = 0; c < 5; c++) {
    const sites = all.filter(n => n%2 !== a && n%3 !== b && n%5 !== c);
    out.push({profile: [a,b,c], tree: branch(sites, primes.slice(3))});
  }
  return out;
}

const out = process.argv[2] || dirname(fileURLToPath(import.meta.url));
const old = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71];
for (const [name, length, last, parities, excluded] of [
  ['upper',190,73,[0],[]], ['one-survivor',189,191,[0,1],[]],
  ['shape',189,73,[0,1],[[73,10],[73,34]]]
]) {
  const primes = [...old, last];
  const proof = {length, primes};
  if (excluded.length) proof.excluded_residues = excluded;
  proof.profiles = profiles(primes, length, parities, excluded);
  writeFileSync(join(out, name + '.json'), JSON.stringify(proof) + '\n');
}
