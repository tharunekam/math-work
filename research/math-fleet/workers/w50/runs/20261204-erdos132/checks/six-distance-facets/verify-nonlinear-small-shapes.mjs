import { readFileSync } from "node:fs";
import { resolve } from "node:path";

function gram([a,b,c,d,e,f]) {
  const x=a+b-d, y=a+c-e, z=b+c-f;
  return 8*a*b*c + 2*x*y*z - 2*a*z*z - 2*b*y*y - 2*c*x*x;
}

function matrix(n, word) {
  const result = Array.from({length:n}, () => Array(n).fill(-1));
  let ix=0;
  for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) result[i][j]=result[j][i]=Number(word[ix++]);
  if (ix !== word.length) throw Error("Unexpected word length");
  return result;
}

function determinant(labels, sites, squared) {
  const [a,b,c,d] = sites;
  return gram([[a,b],[a,c],[a,d],[b,c],[b,d],[c,d]].map(([i,j]) => squared[labels[i][j]]));
}

function grid(dimension) {
  if (dimension === 0) return [[]];
  return grid(dimension-1).flatMap(prefix => [0,1,2,3].map(x => [...prefix,x]));
}

function polynomial(coefficients, monomials, point) {
  return coefficients.reduce((sum, coefficient, i) =>
    sum + coefficient * monomials[i].reduce((m, exponent, j) => m * point[j] ** exponent, 1), 0);
}

function checkRhombi(labels, rhombi, squares) {
  for (const q of rhombi) {
    if (new Set([q.a,q.b,q.c,q.d]).size !== 4) throw Error("Rhombus repeats an index");
    const sides = [[q.a,q.c],[q.a,q.d],[q.b,q.c],[q.b,q.d]].map(([i,j])=>labels[i][j]);
    if (new Set(sides).size !== 1) throw Error("Invalid equal-radii witness");
    const actual = Array(6).fill(0);
    for (const [vertex,sign] of [[q.a,1],[q.b,1],[q.c,-1],[q.d,-1]]) {
      if (vertex!==q.x) actual[labels[vertex][q.x]] += sign;
      if (vertex!==q.y) actual[labels[vertex][q.y]] -= sign;
    }
    const first = q.v.findIndex(x=>x!==0);
    if (first<0 || actual[first]===0 || actual.some((x,i)=>x*q.v[first]!==q.v[i]*actual[first])) {
      throw Error("Incorrect rhombus coefficients");
    }
    if (q.v.reduce((s,x,i)=>s+x*squares[i],0)!==0) throw Error("Parametrized lengths violate a rhombus");
  }
}

function verify(rows, source) {
  const namedWord = (n, i) => {
    const block = source.match(new RegExp("def words"+n+" : List String := \\[([\\s\\S]*?)\\]"))[1];
    return [...block.matchAll(/"([0-5]+)"/g)][i][1];
  };
  let evaluations=0;
  const q9=rows.word9, d12=rows.dodecagon, center=rows.center;
  const systems=[
    {record:q9,n:12,index:9,vars:2,mon:q9.monomials,sites:q9.gram_equations,rhombi:q9.rhombus_equations,
     values:([y,z])=>[y-1,z+2,3,1,y,z], cert:q9.certificates, targets:([y,z])=>[y+z-2,4*z-1]},
    {record:d12,n:12,index:13,vars:3,mon:d12.monomials,sites:d12.gram_equations,rhombi:d12.rhombus_equations,
     values:([t,y,z])=>[4,-t+y+z,2,t,y,z],cert:d12.identities,targets:([t,y,z])=>[y+z-4,z*z+3*y-12]}
  ];
  for (const sys of systems) {
    if (sys.record.word!==namedWord(sys.n,sys.index)) throw Error("Wrong catalogue word");
    const labels=matrix(sys.n,sys.record.word);
    for (const point of grid(sys.vars)) {
      const values=sys.values(point);
      checkRhombi(labels,sys.rhombi,values);
      const minors=sys.sites.map(q=>{
        const actual=determinant(labels,q.sites,values);
        if (actual!==polynomial(q.poly,sys.mon,point)) throw Error("Incorrect polynomial expansion");
        evaluations++;
        return actual;
      });
      sys.cert.forEach((cert,i)=>{
        const lhs=cert.coefficients.reduce((s,c,j)=>s+c*minors[j],0);
        if (lhs!==cert.scale*sys.targets(point)[i]) throw Error("Wrong Gram combination");
      });
    }
  }
  const plain=matrix(12,d12.word);
  for (const t of [0,1,2,3]) {
    const minor=determinant(plain,d12.last_gram_with_y_1_z_3.sites,[4,4-t,2,t,1,3]);
    if (minor!==-8*(t*t-4*t+1)) throw Error("Wrong remaining dodecagon polynomial");
    evaluations++;
  }
  for (const row of center.rows) {
    const labels=matrix(row.n,namedWord(row.n,row.i));
    for (const t of [0,1,2,3]) {
      const values=[3,2,t,4-t,1,4];
      checkRhombi(labels,row.rhombi,values);
      if (determinant(labels,row.quad.sites,values)!==row.quad.multiplier*(t*t-4*t+1)) {
        throw Error("Wrong centered-rim polynomial");
      }
      evaluations++;
    }
  }
  return {exact_minor_evaluations:evaluations, word9:"4z=1,y+z=2", plain_dodecagon:"y+z=4,z^2+3y=12,t^2-4t+1=0", centered_dodecagons:2};
}

const root=process.argv[2];
const data=name=>JSON.parse(readFileSync(resolve(root,name),"utf8"));
const packet={
  word9:data("twelve-word-nine-metric-rigidity.json"),
  dodecagon:data("twelve-undecorated-dodecagon-rigidity.json"),
  center:data("dodecagon-center-palette-rigidity.json")
};
// Every determinant and every displayed linear combination has degree at most
// three in each variable. A four-by-four-by-four interpolation grid is exact.
console.log(JSON.stringify(verify(packet,readFileSync(resolve(root,"SixColourWords.lean"),"utf8"))));
