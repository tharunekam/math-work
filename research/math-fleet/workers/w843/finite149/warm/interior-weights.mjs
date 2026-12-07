/** Select a possible weighted obstruction. Every output must pass check-piece.mjs.
 * Minimize the sum of prime-class capacities with positive normalized site weights.
 * The barrier uses log(weight) and log(capacity - class weight). An equality-
 * constrained Newton step preserves the total weight. Only the rounded integer
 * difference between mass and remaining capacities is used to accept a leaf.
 */
export function interiorWeights(sites, primes, budget = 85) {
  const n = sites.length, m = n + primes.length;
  if (!n) return null;
  const groups = primes.map(p => {
    const rows = Array.from({length:p}, () => []);
    sites.forEach((site, i) => rows[site % p].push(i));
    return rows.filter(row => row.length > 0);
  });
  function certificate(weights) {
    const total = weights.reduce((a, b) => a + b, 0);
    let price = 0;
    for (const rows of groups) {
      let largest = 0;
      for (const row of rows) {
        let s = 0;
        for (const i of row) s += weights[i];
        if (s > largest) largest = s;
      }
      price += largest;
      if (price >= total) return null;
    }
    return {type:"weights", sites:sites.flatMap((site,i) => weights[i] ? [[site,weights[i]]] : [])};
  }
  let witness = certificate(Array(n).fill(1));
  if (witness) return witness;
  const x = new Float64Array(m);
  x.fill(1/n, 0, n);
  for(let g=0; g<groups.length;g++) x[n+g] = 0.04 + Math.max(...groups[g].map(row=>row.length/n));
  let tau = 1000;
  const direction = new Float64Array(m), hess = new Float64Array(m*m), grad = new Float64Array(m);
  const rowDot = (row, vec) => {let v = 0;for(const i of row)v+=vec[i];return v;};
  function objective(v,t){
    let o=0;
    for(let i=0;i<n;i++){if(v[i]<=0)return Infinity;o-=Math.log(v[i]);}
    for(let g=0;g<groups.length;g++){
      const c=v[n+g];o+=t*c;
      for(const row of groups[g]){const s=c-rowDot(row,v);if(s<=0)return Infinity;o-=Math.log(s);}
    }
    return o;
  }
  function solve(y) {
    for(let i=0;i<m;i++){let s=y[i];for(let j=0;j<i;j++)s-=hess[i*m+j]*y[j];y[i]=s/hess[i*m+i];}
    for(let i=m-1;i>=0;i--){let s=y[i];for(let j=i+1;j<m;j++)s-=hess[j*m+i]*y[j];y[i]=s/hess[i*m+i];}
  }
  for(let iteration=0;iteration<budget;iteration++){
    if(iteration%2===0){
      for(const scale of [32,256,4096,65536,1048576,16777216]){
        witness=certificate(Array.from(x.slice(0,n),v=>Math.max(0,Math.round(v*n*scale))));
        if(witness)return witness;
      }
    }
    if (iteration >= 8 && iteration % 3 === 2) {
      const coverage = new Float64Array(n);
      for (let g = 0; g < groups.length; g++) {
        const rows = groups[g];
        const probabilities = rows.map(row => 1 / (x[n + g] - rowDot(row, x)));
        const norm = probabilities.reduce((a, b) => a + b, 0);
        for (let j = 0; j < rows.length; j++) {
          for (const i of rows[j]) coverage[i] += probabilities[j] / norm;
        }
      }
      if (coverage.every(v => v > 1 + 1e-8)) return null;
    }
    hess.fill(0);grad.fill(0);
    for(let i=0;i<n;i++){grad[i]=-1/x[i];hess[i*m+i]=1/(x[i]*x[i]);}
    for(let g=0;g<groups.length;g++){
      const c=n+g;grad[c]=tau;
      for(const row of groups[g]){
        const l=1/(x[c]-rowDot(row,x)),w=l*l;
        grad[c]-=l;hess[c*m+c]+=w;
        for(const i of row){grad[i]+=l;hess[c*m+i]-=w;for(const j of row){if(j<=i)hess[i*m+j]+=w;}}
      }
    }
    for(let i=0;i<m;i++){
      for(let j=0;j<=i;j++){let v=hess[i*m+j];for(let k=0;k<j;k++)v-=hess[i*m+k]*hess[j*m+k];if(i===j){if(!(v>0))return null;hess[i*m+i]=Math.sqrt(v);}else hess[i*m+j]=v/hess[j*m+j];}
    }
    for(let j=0;j<m;j++)direction[j]=-grad[j];
    const normal=new Float64Array(m);normal.fill(1,0,n);
    solve(direction);solve(normal);
    let dir=0, norm=0;for(let j=0;j<n;j++){dir+=direction[j];norm+=normal[j];}
    let slope=0;
    for(let j=0;j<m;j++){direction[j]-=dir/norm*normal[j];slope+=grad[j]*direction[j];}
    if(-slope<0.1){tau*=5;if(tau>4e7)return null;continue;}
    const begin=objective(x,tau), next=new Float64Array(m);
    let alpha=1;
    for(;alpha>=1e-12;alpha*=0.5){for(let j=0;j<m;j++)next[j]=x[j]+alpha*direction[j];if(objective(next,tau)<=begin+0.05*alpha*slope)break;}
    if(alpha<1e-12)return null;
    x.set(next);
  }
  return null;
}
