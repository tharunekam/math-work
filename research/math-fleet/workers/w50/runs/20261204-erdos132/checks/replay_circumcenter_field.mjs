// Cramer's rule over the integers recovers exact rational circumcenters.
const points = [];
for (let i = -4n; i <= 4n; i++) for (let j = -4n; j <= 4n; j++) points.push([i,j]);
const norm = ([x,y]) => x*x+y*y;
const sqNumerator = (p,u,v,d) => (p[0]*d-u)**2n+(p[1]*d-v)**2n;
let triples=0, collinear=0, recovered=0, nonintegral=0;
for (let i=0; i<points.length; i++) for (let j=0; j<i; j++) for (let k=0;k<j;k++) {
  ++triples;
  const [p,q,r]=[points[i],points[j],points[k]];
  const [a,b,c,d]=[2n*(q[0]-p[0]),2n*(q[1]-p[1]),2n*(r[0]-p[0]),2n*(r[1]-p[1])];
  const det=a*d-b*c;
  if (det===0n) { ++collinear; continue; }
  const e=norm(q)-norm(p), f=norm(r)-norm(p);
  const [u,v]=[e*d-b*f,a*f-e*c];
  const rad=sqNumerator(p,u,v,det);
  if (rad!==sqNumerator(q,u,v,det)||rad!==sqNumerator(r,u,v,det)) throw Error('circle identity');
  if (u%det||v%det) ++nonintegral;
  ++recovered;
}
const result={gridSide:9,triples,collinear,recovered,nonintegral,failures:0};
console.log(JSON.stringify(result,null,2));
