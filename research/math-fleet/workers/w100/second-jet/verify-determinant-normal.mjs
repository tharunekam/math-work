// Verify fixed full-rank minors of the literal coupled normal equations.
// Polynomial terms encode third derivatives. The symmetric-matrix example
// uses sqrt(2) = 439 modulo 1009 in its Frobenius-orthonormal coordinates.

function independentMinor(dimension, terms, rows, prime) {
  const reduce = x => (x % prime + prime) % prime;
  const indices = [];
  for(let i=0;i<dimension;i++)for(let j=i;j<dimension;j++)for(let k=j;k<dimension;k++)indices.push([i,j,k]);
  function compositions(sum, width) {
    if(width===1) return [[sum]];
    const output=[];
    for(let first=0;first<=sum;first++)for(const rest of compositions(sum-first,width-1))output.push([first,...rest]);
    return output;
  }
  const quartic = compositions(4,dimension), cubic=compositions(3,dimension);
  function trilinearProduct(coeffs,u,v){
    const out = Array(dimension).fill(0);
    for(const [coefficient,[i,j,k]] of coeffs) {
      out[i]+=coefficient*(u[j]*v[k]+u[k]*v[j]);
      out[j]+=coefficient*(u[i]*v[k]+u[k]*v[i]);
      out[k]+=coefficient*(u[i]*v[j]+u[j]*v[i]);
    }
    return out.map(reduce);
  }
  const C=(u,v)=>trilinearProduct(terms,u,v);
  const dimensionM=dimension*dimension;
  const unknowns=dimensionM+indices.length;
  function basisD(triple,u,v){
    const [i,j,k]=triple;
    const out=Array(dimension).fill(0);
    if(i===k){out[i]=reduce(u[i]*v[i]);return out;}
    if(i===j){out[i]=reduce(u[i]*v[k]+u[k]*v[i]);out[k]=reduce(u[i]*v[i]);return out;}
    if(j===k){out[i]=reduce(u[j]*v[j]);out[j]=reduce(u[i]*v[j]+u[j]*v[i]);return out;}
    return trilinearProduct([[1,triple]],u,v);
  }
  function dot(u,v){return reduce(u.reduce((a,t,i)=>a+t*v[i],0));}
  const matrix=rows.map(row=>{
    const scalar=row<quartic.length;
    const x=scalar?quartic[row]:cubic[Math.floor((row-quartic.length)/dimension)];
    const index=scalar?0:(row-quartic.length)%dimension;
    const F=C(x,x),rest=Array(unknowns).fill(0);
    for(let column=0;column<dimensionM;column++){
      const i=Math.floor(column/dimension),j=column%dimension;
      const Mx=Array(dimension).fill(0),MF=Array(dimension).fill(0);
      Mx[i]=x[j];MF[i]=F[j];
      if(scalar)rest[column]=reduce(5*dot(MF,F)-4*dot(C(x,Mx),F));
      else rest[column]=reduce(2*C(x,C(x,Mx))[index]+5*C(x,MF)[index]-2*C(Mx,F)[index]);
    }
    if(!scalar)indices.forEach((triple,j)=>{
      rest[dimensionM+j]=reduce(C(x,basisD(triple,x,x))[index]-2*basisD(triple,x,F)[index]);
    });
    return rest;
  });
  let determinant=1;
  for(let k=0;k<matrix.length;k++){
    const pivot=matrix.findIndex((row,i)=>i>=k&&row[k]!==0);
    if(pivot<0)return 0;
    if(pivot!==k){[matrix[k],matrix[pivot]]=[matrix[pivot],matrix[k]];determinant=reduce(-determinant);}
    const value=matrix[k][k];determinant=reduce(determinant*value);
    let inv=1;while(reduce(inv*value)!==1)inv++;
    for(let i=k+1;i<matrix.length;i++){
      const scale=reduce(matrix[i][k]*inv);
      if(!scale)continue;
      for(let j=k;j<matrix.length;j++)matrix[i][j]=reduce(matrix[i][j]-scale*matrix[k][j]);
    }
  }
  return determinant;
}

const examples = {
  "symmetric3": {
    "dimension": 6,
    "terms": [
      [
        878,
        [
          0,
          1,
          2
        ]
      ],
      [
        2,
        [
          3,
          4,
          5
        ]
      ],
      [
        -439,
        [
          0,
          5,
          5
        ]
      ],
      [
        -439,
        [
          1,
          4,
          4
        ]
      ],
      [
        -439,
        [
          2,
          3,
          3
        ]
      ]
    ],
    "rows": [
      0,
      1,
      5,
      3,
      6,
      7,
      39,
      2,
      8,
      9,
      10,
      11,
      16,
      15,
      14,
      13,
      12,
      17,
      19,
      20,
      18,
      21,
      22,
      23,
      24,
      25,
      26,
      27,
      28,
      29,
      30,
      32,
      127,
      129,
      130,
      35,
      336,
      246,
      186,
      150,
      132,
      126,
      247,
      187,
      151,
      133,
      128,
      188,
      152,
      134,
      135,
      153,
      138,
      139,
      136,
      137,
      131,
      253,
      193,
      157,
      140,
      141,
      192,
      156,
      144,
      146,
      159,
      145,
      147,
      142,
      143,
      148,
      206,
      162,
      158,
      170,
      155,
      154,
      160,
      161,
      163,
      164,
      168,
      165,
      166,
      149,
      169,
      167,
      171,
      172,
      173,
      174
    ],
    "prime": 1009,
    "residue": 693
  },
  "full3": {
    "dimension": 9,
    "terms": [
      [
        1,
        [
          0,
          4,
          8
        ]
      ],
      [
        1,
        [
          1,
          5,
          6
        ]
      ],
      [
        1,
        [
          2,
          3,
          7
        ]
      ],
      [
        -1,
        [
          2,
          4,
          6
        ]
      ],
      [
        -1,
        [
          1,
          3,
          8
        ]
      ],
      [
        -1,
        [
          0,
          5,
          7
        ]
      ]
    ],
    "rows": [
      16,
      20,
      39,
      137,
      140,
      139,
      130,
      131,
      133,
      215,
      19,
      48,
      149,
      141,
      138,
      154,
      127,
      128,
      146,
      147,
      40,
      150,
      148,
      161,
      132,
      129,
      162,
      164,
      168,
      163,
      70,
      42,
      33,
      43,
      41,
      50,
      223,
      221,
      151,
      75,
      44,
      32,
      45,
      49,
      55,
      224,
      220,
      595,
      74,
      35,
      152,
      52,
      53,
      153,
      183,
      185,
      135,
      80,
      58,
      59,
      134,
      144,
      214,
      216,
      222,
      143,
      71,
      72,
      30,
      597,
      155,
      211,
      252,
      210,
      596,
      76,
      77,
      598,
      600,
      599,
      217,
      1579,
      1314,
      1062,
      873,
      675,
      594,
      621,
      603,
      648,
      1255,
      1063,
      810,
      676,
      612,
      622,
      604,
      649,
      1003,
      819,
      677,
      605,
      623,
      614,
      650,
      814,
      678,
      606,
      624,
      615,
      651,
      679,
      601,
      625,
      607,
      652,
      589,
      616,
      602,
      608,
      535,
      544,
      562,
      508,
      517,
      499,
      1254,
      1072,
      811,
      748,
      613,
      631,
      630,
      658,
      1002,
      812,
      703,
      632,
      657,
      702,
      659,
      813,
      750,
      617,
      633,
      705,
      660,
      707,
      619,
      634,
      681,
      661,
      588,
      618,
      709,
      620,
      534,
      543,
      561,
      507,
      516,
      498,
      1011,
      821,
      704,
      749,
      722,
      713,
      785,
      817,
      714,
      871,
      723,
      786,
      822,
      687,
      735,
      706,
      690,
      708,
      732,
      725,
      710,
      751,
      552,
      570,
      626,
      525,
      609,
      654,
      883,
      839,
      838,
      847,
      820,
      864,
      686,
      730,
      712,
      685,
      766,
      586,
      721,
      784,
      640,
      532,
      541,
      559,
      505,
      514,
      496,
      738,
      684,
      711,
      693,
      729,
      585,
      720,
      731,
      639,
      531,
      540,
      558,
      504,
      513,
      495,
      747,
      667,
      666,
      765,
      549,
      567,
      1000,
      522,
      999,
      1008,
      865,
      829,
      874,
      767,
      756,
      1012,
      774,
      783,
      1020,
      1029
    ],
    "prime": 1009,
    "residue": 689
  }
};
if (439 * 439 % 1009 !== 2) throw new Error("Incorrect Frobenius-coordinate square root");
for (const [name, example] of Object.entries(examples)) {
  const {dimension, terms, rows, prime, residue} = example;
  const unknowns = dimension ** 2 + dimension * (dimension + 1) * (dimension + 2) / 6;
  if (rows.length !== unknowns || new Set(rows).size !== unknowns) throw new Error(name + ": invalid minor");
  const actual = independentMinor(dimension, terms, rows, prime);
  if (actual !== residue || !actual) throw new Error(name + ": determinant mismatch");
  console.log(JSON.stringify({name, dimension, unknowns, prime, determinant: actual}));
}
