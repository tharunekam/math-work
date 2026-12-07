// The 24 unit Hurwitz quaternions are a noncommuting subgroup of SU(2).
// Four integer coordinates represent twice the usual quaternion coordinates.
// The identity is [2,0,0,0]. For q=(a,b,c,d)/2, twice the normalized
// Wilson action is 2-a. No floating-point approximation enters a group product.
const elements = [];
for (let axis = 0; axis < 4; ++axis) {
  for (const sign of [1, -1]) {
    const q = [0, 0, 0, 0];
    q[axis] = 2 * sign;
    elements.push(q);
  }
}
for (let bits = 0; bits < 16; ++bits) {
  elements.push(Array.from({length: 4}, (_, i) => (bits & (1 << i)) ? -1 : 1));
}
const ids = new Map(elements.map((q, i) => [q.join(","), i]));
const getId = q => {
  const id = ids.get(q.join(","));
  if (id === undefined) throw Error("Quaternion is outside the binary tetrahedral group");
  return id;
};
const mul = elements.map(([a, b, c, d]) => elements.map(([e, f, g, h]) =>
  getId([a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f,
         a*h+b*g-c*f+d*e].map(v => v/2))));
const inverse = elements.map(([a, b, c, d]) => getId([a, -b, -c, -d]));
const actionTwice = elements.map(q => 2 - q[0]);
for (let a=0; a<24; ++a) for (let b=0; b<24; ++b) for (let c=0; c<24; ++c) {
  if (mul[mul[a][b]][c] !== mul[a][mul[b][c]]) throw Error("Group multiplication");
}
const conj = (h, a) => mul[mul[h][a]][inverse[h]];
const contour = (bottom, right, top, left) =>
  mul[mul[bottom][right]][mul[inverse[top]][inverse[left]]];

function verify() {
  let fields = 0, rectangles = 0, noncentral = 0, nontrivial = 0, wrongOrderDetected = 0;
  const check = (width, height, lattice) => {
    const edge = (x,y,i) => lattice[2*((y%height)*width + (x%width))+i];
    const loop = (w,h) => {
      let left=0, right=0, bottom=0, top=0, allRows=0, allRowsReversed=0, cellCost=0;
      for (let i=0; i<w; ++i) {
        bottom=mul[bottom][edge(i,0,0)];
        top=mul[top][edge(i,h,0)];
      }
      for (let y=0; y<h; ++y) {
        let topPrefix=0, rowBottom=0, row=0;
        for (let x=0; x<w; ++x) {
          const p=contour(edge(x,y,0), edge(x+1,y,1), edge(x,y+1,0), edge(x,y,1));
          const q=mul[mul[edge(0,y,1)][topPrefix]][inverse[edge(x,y,1)]];
          row=mul[row][conj(q,p)];
          topPrefix=mul[topPrefix][edge(x,y+1,0)];
          rowBottom=mul[rowBottom][edge(x,y,0)];
          cellCost += actionTwice[p];
        }
        if (row !== contour(rowBottom,edge(w,y,1),topPrefix,edge(0,y,1)))
          throw Error("Strip Stokes identity");
        const basedRow=conj(left,row);
        allRows=mul[allRows][basedRow];
        allRowsReversed=mul[basedRow][allRowsReversed];
        left=mul[left][edge(0,y,1)];
        right=mul[right][edge(w,y,1)];
      }
      const boundary=contour(bottom,right,top,left);
      if (allRows !== boundary) throw Error("Rectangle Stokes identity");
      if (actionTwice[boundary] > (w*h)*cellCost) throw Error("Rectangle action bound");
      if (boundary !== 0) ++nontrivial;
      if (boundary > 1) ++noncentral;
      if (boundary !== allRowsReversed) ++wrongOrderDetected;
      ++rectangles;
    };
    for (const [w,h] of [[0,0],[1,1],[2,3],[3,2],[width+1,height+2]]) loop(w,h);
    ++fields;
  };
  for(let a=0;a<24;++a) for(let b=0;b<24;++b) check(1,1,[a,b]);
  for(let bits=0;bits<24**4;++bits) {
    let t=bits;
    const field = Array.from({length:4}, () => { const e=t%24; t=Math.floor(t/24); return e; });
    check(2,1,field);
  }
  let seed=752683;
  const next=()=> { seed=(Math.imul(seed,1664525)+1013904223)>>>0; return seed; };
  for(let n=0;n<256;++n) {
    const width=2+n%5, height=2+Math.floor(n/5)%5;
    check(width,height,Array.from({length:2*width*height},()=>Math.floor(next()/65536)%24));
  }
  if (!wrongOrderDetected || !noncentral) throw Error("Examples did not distinguish the ordering");
  return {groupOrder:elements.length, fields, rectangles, nontrivial, noncentral, wrongOrderDetected};
}

function translatedContours() {
  let seed = 931507, fields = 0, translatedRectangles = 0;
  const random = () => { seed = (Math.imul(1664525, seed) + 1013904223) >>> 0; return seed >>> 12; };
  const boundary = (field, l, w, h) => {
    const edge = (x,y,i) => field[2*((y%l)*l+(x%l))+i];
    let bottom=0, right=0, top=0, left=0;
    for (let i=0; i<w; ++i) {
      bottom=mul[bottom][edge(i,0,0)]; top=mul[top][edge(i,h,0)];
    }
    for (let j=0; j<h; ++j) {
      right=mul[right][edge(w,j,1)]; left=mul[left][edge(0,j,1)];
    }
    return contour(bottom,right,top,left);
  };
  for (let l=2; l<=7; ++l) for (let n=0; n<48; ++n) {
    const field=Array.from({length:2*l*l}, () => random()%24);
    const first=field[0];
    for (let w=1; w<=l; ++w) for (let h=1; h<l; ++h) {
      const base=boundary(field,l,w,h);
      for (let a=0; a<24; ++a) {
        field[0]=mul[a][first];
        if (boundary(field,l,w,h)!==mul[a][base]) throw Error("Single-link translation failed");
        ++translatedRectangles;
      }
      field[0]=first;
    }
    ++fields;
  }
  const failures = [];
  for (const [w,h] of [[3,1],[1,2]]) {
    const field=Array(8).fill(0);
    field[0]=2;
    const actual=boundary(field,2,w,h);
    if (actual===2) throw Error("Wrapped counterexample failed");
    failures.push({l:2,w,h,expected:2,actual});
  }
  return {groupOrder:elements.length,fields,translatedRectangles,wrappedCounterexamples:failures};
}

function siteReflection() {
  let seed = 173809, fields = 0, reflectedSites = 0, comparedPlaquettes = 0;
  let sensitive = 0, gluedPairs = 0, boundaryPlaquettes = 0;
  const randomLink = () => {
    seed = (Math.imul(seed,1664525) + 1013904223) >>> 0;
    return (seed >>> 12) % elements.length;
  };
  for (const width of [1,2,3,4,6]) {
    const vol = width ** 4, pow = [1,width,width**2,width**3];
    const coord = (x,k) => Math.floor(x/pow[k]) % width;
    const step = (x,k) => x + (coord(x,k)+1===width ? 1-width : 1)*pow[k];
    const directions = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
    const plaq = (field,x,i,j) => contour(field[4*x+i],field[4*step(x,i)+j],
      field[4*step(x,j)+i],field[4*x+j]);
    for (let rep=0; rep<12; ++rep) {
      const U = Array.from({length:4*vol},randomLink);
      const V = Array.from({length:4*vol},randomLink);
      for (let t=0; t<4; ++t) {
        const reflected = x => x + (((width-coord(x,t))%width)-coord(x,t))*pow[t];
        const corner = x => reflected(step(x,t));
        const transform = field => field.map((_,k) => {
          const x = Math.floor(k/4), i=k%4;
          return i===t ? inverse[field[4*corner(x)+t]] : field[4*reflected(x)+i];
        });
        const RU = transform(U);
        if (transform(RU).some((a,k)=>a!==U[k])) throw Error("Link reflection failed involution");
        const even = width%2===0;
        const side = (x,temporal) => {
          const h = coord(x,t), mid=width/2;
          if (!temporal && (h===0 || h===mid)) return 0;
          return h<mid ? 1 : -1;
        };
        const bondSide = k => side(Math.floor(k/4),k%4===t);
        const W = V.map((a,k) => bondSide(k)===0 ? U[k] : a);
        const RW = transform(W);
        const glued = U.map((a,k) => bondSide(k)<0 ? RW[k] : a);
        let energy=0, reflectedEnergy=0, gluedTwice=0, half1=0, half2=0;
        for(let x=0;x<vol;++x) {
          ++reflectedSites;
          for(const [i,j] of directions) {
            const temporal=(i===t || j===t), y=temporal?corner(x):reflected(x);
            const P=plaq(U,y,i,j), Q=plaq(RU,x,i,j);
            let expected=P;
            if(temporal) {
              expected=conj(inverse[U[4*y+t]],inverse[P]);
              if(expected!==inverse[P]) ++sensitive;
            }
            if(Q!==expected) throw Error("Oriented plaquette identity");
            ++comparedPlaquettes;
            energy+=actionTwice[plaq(U,x,i,j)]; reflectedEnergy+=actionTwice[Q];
            if(even) {
              const here=side(x,temporal);
              const sides=[4*x+i,4*step(x,i)+j,4*step(x,j)+i,4*x+j].map(bondSide);
              if(sides.some(v=>v!==0 && v!==here)) throw Error("Plaquette crossed the fixed slice");
              if(side(y,temporal)!==-here) throw Error("Reflection half mismatch");
              if(!here) ++boundaryPlaquettes;
              const m=here<0?0:here+1;
              half1+=m*actionTwice[plaq(U,x,i,j)]; half2+=m*actionTwice[plaq(W,x,i,j)];
              gluedTwice+=2*actionTwice[plaq(glued,x,i,j)];
            }
          }
        }
        if(energy!==reflectedEnergy) throw Error("Wilson energy changed under reflection");
        if(even) {
          if(gluedTwice!==half1+half2) throw Error("Conditional Wilson half-energy factorization");
          ++gluedPairs;
        }
      }
      ++fields;
    }
  }
  if(!sensitive || !gluedPairs || !boundaryPlaquettes) throw Error("Missing nontrivial coverage");
  return {groupOrder:elements.length,fields,reflectedSites,comparedPlaquettes,
    conjugationSensitive:sensitive,gluedPairs,boundaryPlaquettes};
}

const result = process.argv.includes("--site-reflection") ? siteReflection() :
  process.argv.includes("--single-link") ? translatedContours() : verify();
console.log(JSON.stringify(result,null,2));
