import { catalogue, I, add, sqrt, phiSquared } from "./matched-small-fixed-spectra.mjs";

// Half of the determinant of the doubled Gram matrix for four points, with each
// squared distance equal to 1 or x. Integer interpolation recovers this cubic.
function gramPolynomials() {
  const all = new Map();
  for (let mask = 0; mask < 64; mask++) {
    function at(x) {
      const [a,b,c,d,e,f] = Array.from({length:6}, (_,i) => mask & (1 << i) ? x : 1);
      const p=a+b-d, q=a+c-e, r=b+c-f;
      return 4*a*b*c+p*q*r-a*r*r-b*q*q-c*p*p;
    }
    const y=[0,1,2,3].map(at);
    const c3=(y[3]-3*y[2]+3*y[1]-y[0])/6;
    const c2=(y[2]-2*y[1]+y[0]-6*c3)/2;
    const c1=y[1]-y[0]-c2-c3;
    const row=[y[0],c1,c2,c3];
    all.set(row.join(),row);
  }
  return [...all.values()];
}

function combine(shape, rows) {
  const threshold=1+shape.reduce((x,y)=>x+y,0), survivors=[];
  function visit(chosen) {
    if(chosen.length===shape.length) {
      if ([0,1].some(k=>chosen.reduce((n,row)=>n+row[k],0)<threshold)) return;
      if (chosen.some(row=>row[3]) && chosen.filter(row=>row[2]>0).length>1) return;
      survivors.push(chosen);
      return;
    }
    for(const row of rows[shape[chosen.length]]) visit([...chosen,row]);
  }
  visit([]);
  return survivors;
}

const heptagonCases=[];
for (const kind of ["hexagon","heptagon"]) {
  const rows=catalogue(kind);
  for(const shape of [[5,6,7],[6,6,7]]) {
    heptagonCases.push({kind,shape,survivors:combine(shape,rows)});
  }
}
const ratios=[["2",I(2)], ["3",I(3)], ["2+sqrt(3)",add(I(2),sqrt(I(3)))], ["phi^2",phiSquared]];
const threeSix=[];
for(const [name,ratio] of ratios) {
  const diameters=new Map();
  const anchorRows=catalogue("unknown",ratio,null,diameters)[6];
  const fixed=[];
  for(const longest of diameters.values()) {
    const rows=catalogue("fixed",ratio,longest);
    fixed.push({longest:longest.map(String),rows:rows[6],survivors:combine([6,6,6],rows)});
  }
  threeSix.push({name,anchorRows,fixed});
}
console.log(JSON.stringify({gramPolynomials:gramPolynomials(),heptagonCases,threeSix},null,2));
if (heptagonCases.some(row=>row.survivors.length) || threeSix.some(row=>row.fixed.some(c=>c.survivors.length))) {
  throw Error("unresolved residual spectrum");
}
