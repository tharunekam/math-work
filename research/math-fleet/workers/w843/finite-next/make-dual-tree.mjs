import {reflectedProfile} from './odd-reflection.mjs';

function weightedLeaf(sites,free) {
  const groups=free.map(p=>{
    const b=Array.from({length:p},()=>[]);
    for(let j=0;j<sites.length;j++) b[sites[j]%p].push(j);
    return b.filter(row=>row.length);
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

function makeProfiles(cutoff,length,pairs,weightedLeaf) {
  const primes=[];
  for(let p=2;p<=cutoff;p++){let prime=true;for(let q=2;q*q<=p;q++)if(p%q===0){prime=false;break;}if(prime)primes.push(p);}
  const all=Array.from({length},(_,i)=>i+1);
  function build(sites,P) {
    const leaf=weightedLeaf(sites,P);
    if(leaf)return leaf;
    if(!P.length)throw Error("a true cover reached the generator");
    const p=P[0],remaining=P.slice(1);
    return {prime:p,children:Array.from({length:p},(_,r)=>build(sites.filter(n=>n%p!==r),remaining))};
  }
  const profiles=[];
  for(const [b,c] of pairs){
    const sites=all.filter(n=>n%2!==0&&n%3!==b&&n%5!==c);
    profiles.push({profile:[0,b,c],tree:build(sites,primes.slice(3))});
  }
  return profiles;
}



const cutoff = Number(process.argv[2]), length = Number(process.argv[3]);
if (!Number.isInteger(cutoff) || !Number.isInteger(length) || cutoff < 5 || length <= 0 || length % 2) {
  throw new Error("give a prime cutoff and a positive even interval length");
}
const options = process.argv.slice(4);
const single = options.length === 3 && options[0] === "--profile";
if (!single && !(options.length === 0 || (options.length === 1 && options[0] === "--odd-reflection"))) {
  throw new Error("use --odd-reflection, --profile B C, or no option");
}
if (single) {
  const b = Number(options[1]), c = Number(options[2]);
  if (!Number.isInteger(b) || b < 0 || b >= 3 || !Number.isInteger(c) || c < 0 || c >= 5) {
    throw new Error("profile indices must be residues modulo 3 and 5");
  }
  const row = makeProfiles(cutoff, length, [[b, c]], weightedLeaf);
  console.log(JSON.stringify({cutoff, length, profiles: row}));
} else {
const pairs = Array.from({length: 15}, (_, i) => [Math.floor(i / 5), i % 5]);
const useReflection = options.length === 1;
if (useReflection && cutoff > length) throw new Error("the reflection table requires cutoff <= length");
const representatives = useReflection ? pairs.filter(([b, c]) =>
  5 * b + c <= 5 * ((length - b) % 3) + ((length - c) % 5)) : pairs;
const profiles = makeProfiles(cutoff, length, representatives, weightedLeaf);
if (useReflection) {
  for (const row of [...profiles]) {
    const [, b, c] = row.profile;
    if (b !== (length - b) % 3 || c !== (length - c) % 5) profiles.push(reflectedProfile(row, length));
  }
  profiles.sort((a, b) => 5 * (a.profile[1] - b.profile[1]) + a.profile[2] - b.profile[2]);
}
const certificate = {cutoff, length, profiles};
if (useReflection) certificate.odd_reflection = true;
console.log(JSON.stringify(certificate));
}
