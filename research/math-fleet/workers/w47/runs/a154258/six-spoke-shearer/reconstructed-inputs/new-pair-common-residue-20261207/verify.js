"use strict";
// Exact pinned input rows and observed two-method receipt. Run node verify.js.
const inputs=[
  {
    "full": [
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ]
    ],
    "mode": 3,
    "partial": {
      "7": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ],
      "11": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ]
    },
    "prime": "201562805274601",
    "support": [
      7,
      11
    ]
  },
  {
    "full": [
      [
        6,
        6,
        12
      ],
      [
        6,
        6,
        12
      ],
      [
        6,
        6,
        12
      ],
      [
        6,
        6,
        12
      ],
      [
        6,
        6,
        12
      ],
      [
        6,
        6,
        12
      ]
    ],
    "mode": 1,
    "partial": {
      "11": [
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ]
      ],
      "13": [
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ],
        [
          2,
          2,
          4
        ]
      ]
    },
    "prime": "1784714380021",
    "support": [
      11,
      13
    ]
  },
  {
    "full": [
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ]
    ],
    "mode": 3,
    "partial": {
      "11": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ],
      "19": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ]
    },
    "prime": "33764611012023916533188791",
    "support": [
      11,
      19
    ]
  },
  {
    "full": [
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ]
    ],
    "mode": 3,
    "partial": {
      "11": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ],
      "19": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ]
    },
    "prime": "757496369690603722753654939",
    "support": [
      11,
      19
    ]
  },
  {
    "full": [
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ]
    ],
    "mode": 3,
    "partial": {
      "7": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ],
      "31": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ]
    },
    "prime": "54366683250988923781",
    "support": [
      7,
      31
    ]
  },
  {
    "full": [
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ],
      [
        2,
        2,
        2
      ]
    ],
    "mode": 3,
    "partial": {
      "7": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ],
      "31": [
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ],
        [
          2,
          2,
          2
        ]
      ]
    },
    "prime": "48282180899878210475423243434581382508315282361154991221",
    "support": [
      7,
      31
    ]
  }
];
const receipt={
  "summary": {
    "source_model": "cbe02edb8b1e57fd862134998bb464390d8e6dca",
    "excluded_prior": 123,
    "primes": 6,
    "comparisons": 72,
    "strict": 49,
    "total_deficit": 112,
    "ordered_pair_visits_per_method": 9980064,
    "scope": "Exact capped opposite-phase common-residue maxima; no new uniform threshold or Lean result."
  },
  "rows": [
    {
      "support": [
        7,
        11
      ],
      "prime": "201562805274601",
      "mode": 3,
      "masks": [
        {
          "mask": 0,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 1,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 2,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 3,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 4,
              "deficit": 0,
              "residue": "138525374945300"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            }
          ]
        }
      ],
      "visits": 284592
    },
    {
      "support": [
        11,
        13
      ],
      "prime": "1784714380021",
      "mode": 1,
      "masks": [
        {
          "mask": 0,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 4,
              "deficit": 0,
              "residue": "0"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 4,
              "deficit": 0,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 4,
              "deficit": 0,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 1,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 8,
              "joint": 4,
              "deficit": 4,
              "residue": "0"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 8,
              "joint": 4,
              "deficit": 4,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 8,
              "joint": 4,
              "deficit": 4,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 2,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 8,
              "joint": 4,
              "deficit": 4,
              "residue": "0"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 8,
              "joint": 4,
              "deficit": 4,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 8,
              "joint": 4,
              "deficit": 4,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 3,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 24,
              "joint": 18,
              "deficit": 6,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 24,
              "joint": 18,
              "deficit": 6,
              "residue": "1"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 24,
              "joint": 18,
              "deficit": 6,
              "residue": "1"
            }
          ]
        }
      ],
      "visits": 981552
    },
    {
      "support": [
        11,
        19
      ],
      "prime": "33764611012023916533188791",
      "mode": 3,
      "masks": [
        {
          "mask": 0,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 1,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 2,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 3,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 4,
              "deficit": 0,
              "residue": "3265328885929987284478498"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            }
          ]
        }
      ],
      "visits": 2096688
    },
    {
      "support": [
        11,
        19
      ],
      "prime": "757496369690603722753654939",
      "mode": 3,
      "masks": [
        {
          "mask": 0,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 1,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 2,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 3,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 4,
              "deficit": 0,
              "residue": "151499273938120744550730988"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            }
          ]
        }
      ],
      "visits": 2096688
    },
    {
      "support": [
        7,
        31
      ],
      "prime": "54366683250988923781",
      "mode": 3,
      "masks": [
        {
          "mask": 0,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 1,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 2,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 3,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 4,
              "deficit": 0,
              "residue": "2559925125211519026"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            }
          ]
        }
      ],
      "visits": 2260272
    },
    {
      "support": [
        7,
        31
      ],
      "prime": "48282180899878210475423243434581382508315282361154991221",
      "mode": 3,
      "masks": [
        {
          "mask": 0,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 2,
              "joint": 2,
              "deficit": 0,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 1,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 2,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "1"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 2,
              "deficit": 2,
              "residue": "0"
            }
          ]
        },
        {
          "mask": 3,
          "pairs": [
            {
              "j": 0,
              "k": 3,
              "independent": 4,
              "joint": 4,
              "deficit": 0,
              "residue": "38625744719902568380338594747665106006652225888923992977"
            },
            {
              "j": 1,
              "k": 4,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            },
            {
              "j": 2,
              "k": 5,
              "independent": 4,
              "joint": 3,
              "deficit": 1,
              "residue": "4"
            }
          ]
        }
      ],
      "visits": 2260272
    }
  ]
};
function verifyCoupled(row,method) {
 const P=BigInt(row.prime),[q0,q1]=row.support,D=q0*q1,H=row.mode*D;
 const f=[0n,1n];for(let i=2;i<=6*D+2;i++)f.push((f[i-1]+f[i-2])%P);
 function dbl(n){if(!n)return [0n,1n];const [a,b]=dbl(n>>1),c=a*((2n*b+P-a)%P)%P,d=(a*a+b*b)%P;return n&1?[d,(c+d)%P]:[c,d]}
 const fib=n=>method===0?f[n]:dbl(n)[0];
 for(const n of [2*H,...[2,q0,q1,...row.mode===3?[3]:[]].map(q=>2*H/q)]){const hit=fib(n)===0n&&fib(n+1)===1n;if(hit!==(n===2*H))throw Error("period");}
 const A=[2,4].map(h=>Array.from({length:D},(_,a)=>fib(6*a+h)));
 const Z=Array.from({length:6},(_,j)=>Array.from({length:D},(_,b)=>fib(6*b+j)**2n%P));
 const norm=x=>x>=P?x-P:x;
 let visits=0;
 function phase(j,d){
   const comp=D/d,top=new Map(),raw=[0,0,0];
   function observe(r,a,b){raw[0]=Math.max(raw[0],a);raw[1]=Math.max(raw[1],b);raw[2]=Math.max(raw[2],a+b);
     const c=Math.min((row.mode===1?2:1)*d,Math.min(d,a)+Math.min(d,b));if(c>(top.get(r)||0))top.set(r,c);}
   for(let g=0;g<comp;g++){
     if(method===0){
       const bins=new Map();
       for(let t=g;t<D;t+=comp)for(let h=0;h<2;h++)for(const a of A[h]){const r=norm(a+Z[j][t]);bins.set(r,(bins.get(r)||0)+(h?65536:1));visits++;}
       for(const [r,v] of bins)observe(r,v%65536,Math.floor(v/65536));
     }else{
       const list=[];
       for(let h=1;h>=0;h--)for(let a=D-1;a>=0;a--)for(let t=D-comp+g;t>=0;t-=comp){list.push(2n*norm(A[h][a]+Z[j][t])+BigInt(h));visits++;}
       list.sort((a,b)=>a<b?-1:a>b?1:0);
       let i=0;while(i<list.length){const r=list[i]>>1n;let a=0,b=0;while(i<list.length&&(list[i]>>1n)===r){if(list[i++]&1n)b++;else a++;}observe(r,a,b);}
     }
   }
   if(d>1){const saved=d===D?row.full[j]:row.partial[d][j];if(String(saved)!==String(raw))throw Error("scalar table mismatch "+row.prime+" "+j+" "+d+" "+raw+" "+saved);}
   let max=0;for(const v of top.values())max=Math.max(max,v);
   return {top,max};
 }
 const masks=[];
 for(const [mask,d] of [1,q0,q1,D].entries()){
   const pairs=[];
   for(let j=0;j<3;j++){
     const k=j+3,a=phase(j,d),b=phase(k,d);
     let joint=0,at=0n;
     function consider(r){const v=(a.top.get(r)||0)+(b.top.get(r)||0);if(v>joint||v===joint&&r<at){joint=v;at=r;}}
     for(const r of a.top.keys())consider(r);for(const r of b.top.keys())consider(r);
     const independent=a.max+b.max;
     if(joint>independent||joint<=0)throw Error("joint");
     pairs.push({j,k,independent,joint,deficit:independent-joint,residue:String(at)});
   }
   masks.push({mask,pairs});
 }
 return {support:row.support,prime:row.prime,mode:row.mode,masks,visits};
}
if(require.main===module){for(let i=0;i<inputs.length;i++)for(const method of [0,1])if(JSON.stringify(verifyCoupled(inputs[i],method))!==JSON.stringify(receipt.rows[i]))throw Error("mismatch "+i);console.log(JSON.stringify(receipt,null,2));}
module.exports={verifyCoupled,inputs,receipt};
