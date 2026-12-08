// All coordinates are in units of 10^-7 times the second-largest distance.
// Each polygon vertex has exact homogeneous integer coordinates.
"use strict";

const scale = 10000000n;
const threshold = 15752000n;
const half = threshold / 2n;
const minimumGap = threshold - scale;
const radialTangents = [[8n,15n,17n], [120n,209n,241n], [28n,45n,53n], [60n,91n,109n]];
const upperTangent = [1640n,1281n,2081n];
const divisions = 200n;
const square = (x) => x*x;
const lowerExtent = (square(threshold)-square(scale)) / (2n*threshold);
const upperExtent = scale-lowerExtent;
const step = (upperExtent-lowerExtent+divisions-1n) / divisions;
const minimum = (a,b) => a < b ? a : b;

function floorSqrt(n) {
  if (n < 0n) throw new Error("negative radicand");
  if (n < 2n) return n;
  let x = 1n << ((BigInt(n.toString(2).length)+1n)/2n);
  while (true) {
    const y = (x+n/x)/2n;
    if (y >= x) {
      if (!(square(x)<=n && n<square(x+1n))) throw new Error("invalid radical enclosure");
      return x;
    }
    x=y;
  }
}

function gcd(a,b) {
  while (b !== 0n) [a,b] = [b,a%b];
  return a;
}

function relevantVertices(lines) {
  const vertices = [];
  for (let i=0;i<lines.length;i++) {
    const [a,b,c] = lines[i];
    for (let j=0;j<i;j++) {
      const [d,e,f] = lines[j];
      let h=a*e-b*d;
      if (h===0n) continue;
      let x=c*e-b*f;
      let y=a*f-c*d;
      if (h<0n) [x,y,h]=[-x,-y,-h];
      if (lines.every(([A,B,C]) => A*x+B*y<=C*h)) vertices.push([x,y,h]);
    }
  }
  return vertices;
}

function audit() {
  const [a,b,g]=upperTangent;
  for (const [x,y,z] of [upperTangent,...radialTangents]) {
    if (square(x)+square(y)!==square(z)) throw new Error("invalid circle tangent");
  }
  let parts=0,checks=0;
  let maxNum=0n,maxDen=1n;
  for (let lo=lowerExtent;lo<upperExtent;lo+=step) {
    const u=minimum(lo+step,upperExtent);
    const v=scale-lo;
    const pu=floorSqrt(square(threshold)-square(half+u));
    const qv=floorSqrt(square(threshold)-square(half+v));
    const lines=[[1n,0n,scale-half],[-1n,0n,scale-half],
                 [a,b,g*scale-a*half],[-a,b,g*scale-a*half]];
    for (const [A,B,G] of radialTangents) {
      if (A*threshold>=B*(half+lowerExtent)) throw new Error("uncertified monotonicity");
      lines.push([-A,-B,G*scale-A*u-B*pu],[A,-B,G*scale-A*v-B*qv]);
    }
    const vertices=relevantVertices(lines);
    if (vertices.length<3) throw new Error("empty polygon");
    parts++;
    for (let i=0;i<vertices.length;i++) {
      const [x,y,h]=vertices[i];
      for (let j=0;j<i;j++) {
        const [u,v,k]=vertices[j];
        const den=square(h*k);
        const num=square(x*k-u*h)+square(y*k-v*h);
        if (num>=square(minimumGap)*den) throw new Error("diameter threshold exceeded");
        if (num*maxDen>maxNum*den) [maxNum,maxDen]=[num,den];
        checks++;
      }
    }
  }
  maxDen*=square(scale);
  const divisor=gcd(maxNum,maxDen);
  return {threshold:"1969/1250", polygons:parts, vertex_pairs:checks,
          maximum_squared_separation:{numerator:String(maxNum/divisor),denominator:String(maxDen/divisor)}};
}

console.log(JSON.stringify(audit(),null,2));
