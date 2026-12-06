// Independent scalar ranks for smooth cubics and for cubics with ordinary nodes.
const prime = 1009;
const mod = n => (n % prime + prime) % prime;

function gradient(terms, x) {
  const y = Array(x.length).fill(0);
  for (const [a,b,c,t] of terms) {
    y[a] += t*x[b]*x[c];
    y[b] += t*x[a]*x[c];
    y[c] += t*x[a]*x[b];
  }
  return y;
}

function simplex(n, degree) {
  if (!n) return [[]];
  const points=[];
  for (let k=0;k<=degree;k++)
    for (const rest of simplex(n-1,degree-k)) points.push([k,...rest]);
  return points;
}

function rank(d, terms) {
  const pivots=Array(d*d).fill(null);
  for (const x of simplex(d,4)) {
    const F=gradient(terms,x);
    const diff=Array(d).fill(0);
    // diff[i] is the i-th derivative of |grad f|^2.
    for(let i=0;i<d;i++) {
      const plus=x.slice(), minus=x.slice();
      plus[i]++; minus[i]--;
      const up=gradient(terms,plus), down=gradient(terms,minus);
      for(let j=0;j<d;j++) diff[i]+=(up[j]-down[j])*F[j];
    }
    const row=[];
    for(let i=0;i<d;i++) for(let j=0;j<d;j++)
      row.push(5*F[i]*F[j]-diff[i]*x[j]);
    for(let i=0;i<row.length;i++) {
      const v=mod(row[i]);
      if (!v) continue;
      if (!pivots[i]) {
        let inv=1;
        while(mod(v*inv)!==1) inv++;
        pivots[i]=row.map(x=>mod(x*inv));
        break;
      }
      for(let j=i;j<row.length;j++) row[j]=mod(row[j]-v*pivots[i][j]);
    }
  }
  return pivots.filter(Boolean).length;
}

const harmonic = (x,y) => [[x,x,x,1],[x,y,y,-3]];
const examples = [
  ["smooth real Fermat",3,[[0,0,0,1],[1,1,1,1],[2,2,2,1]],0],
  ["smooth real part of two Fermat cubics",4,[...harmonic(0,1),...harmonic(2,3)],2],
  ["smooth real part of a coupled binary complex cubic",4,
   [...harmonic(0,1),...harmonic(2,3),[0,2,2,1],[0,3,3,-1],[1,2,3,-2]],1],
  ["three coordinate nodes",3,[[0,1,2,1]],0]
];
for (let d=3;d<=7;d++) {
  const terms=[];
  for(let i=0;i<d-1;i++) terms.push([i,i,d-1,1],[i,i,i,i+1]);
  examples.push(["one ordinary node",d,terms,0]);
}
const results=examples.map(([name,d,f,expected])=>{
  const r=rank(d,f);
  if(d*d-r!==expected) throw Error(JSON.stringify({name,d,r,expected}));
  return {name,dimension:d,rank:r,nullity:d*d-r};
});
console.log(JSON.stringify({prime,results},null,2));
