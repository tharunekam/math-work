// Checked bounds for both rank-five Chebyshev curves. Run with Node.
const cases=[
  {
    "abc": [
      "4",
      "21",
      "1398037"
    ],
    "points": [
      [
        "0",
        "117435108"
      ],
      [
        "234870216",
        "3863027877660"
      ],
      [
        "352305324",
        "6937126699776"
      ],
      [
        "704610648",
        "19164822450060"
      ],
      [
        "29356236/25",
        "1947015485184/125"
      ]
    ],
    "factors": {
      "2": 24,
      "3": 8,
      "7": 4,
      "13": 2,
      "17": 2,
      "43": 2,
      "127": 2,
      "569": 2,
      "1398037": 2
    },
    "counts": [
      [
        5,
        8
      ],
      [
        29,
        36
      ]
    ]
  },
  {
    "abc": [
      "8",
      "517",
      "79712049029"
    ],
    "points": [
      [
        "0",
        "329689034783944"
      ],
      [
        "330035077240",
        "3642476998722385824"
      ],
      [
        "1318756139135776",
        "48644495150585567438568"
      ],
      [
        "1978134208703664",
        "88905994137189521251960"
      ],
      [
        "241129017678958024/625",
        "124672588439215967373078768/15625"
      ]
    ],
    "factors": {
      "2": 24,
      "3": 2,
      "11": 4,
      "29": 2,
      "47": 4,
      "73": 2,
      "97": 2,
      "107": 2,
      "509": 2,
      "809": 2,
      "2069": 2,
      "704027": 2,
      "98531581": 2
    },
    "counts": [
      [
        5,
        8
      ],
      [
        7,
        12
      ]
    ]
  }
]
const check=(v,k)=>{if(!v)throw Error(k)}
const abs=x=>x<0n?-x:x
const max=(...v)=>v.reduce((a,b)=>a>b?a:b)
const frac=v=>{const [a,b]=v.split('/').map(BigInt);return [a,b||1n]}
const results=[]
for(const k of cases){
  const [a,b,c]=k.abc.map(BigInt),A=a*b*c,roots=[-a*b,-a*c,-b*c],[e1,e2,e3]=roots
  const a2=-e1-e2-e3,a4=e1*e2+e2*e3+e3*e1,a6=-e1*e2*e3
  const disc=16n*((e1-e2)*(e1-e3)*(e2-e3))**2n
  let reconstruct=1n,rad=1n,floor=1n
  for(const [pstr,e] of Object.entries(k.factors)){
    const p=BigInt(pstr)
    check(p>=2n,'prime input')
    for(let j=2n;j*j<=p;j++)check(p%j!==0n,'primality')
    reconstruct*=p**BigInt(e)
    if(e%12){rad*=p;floor*=p**BigInt(e%12)}
  }
  check(reconstruct===disc&&rad**30n>disc**11n&&floor>10n**37n,'factorization and conductor floor')
  check(11n**11n<4n**11n*10n**5n,'log 10 > 11/5')
  check(104613n*30n**2n<10n**6n*11n**2n,'Petsche logarithm')
  check(37n*11n*10n**18n*11n**6n>5n*10n**15n*30n**6n*14n**2n,'canonical height > 1e-18')
  for(const [xx,yy] of k.points){
    const [x,d]=frac(xx),[y,h]=frac(yy)
    check(y*y*d**3n===h*h*(x-e1*d)*(x-e2*d)*(x-e3*d),'input point')
    check(max(abs(x),d)<10n**18n,'abscissa height')
  }
  const C=max(1n+2n*abs(a4)+8n*abs(a6)+abs(a4*a4-4n*a2*a6),4n*(1n+abs(a2)+abs(a4)+abs(a6)))
  check(C<10n**51n&&51n*7n<40n*9n&&42n+40n<2n*8n**2n,'duplication heights')
  check(8n**5n*(2n*10n**9n)**5n<4n*10n**51n&&8n**4n*(2n*10n**9n)**5n<4n*10n**50n,'lattice bounds')
  for(const [p0,n] of k.counts){
    const p=BigInt(p0);check(disc%p!==0n,'good reduction')
    let ct=1
    for(let x=0n;x<p;x++)for(let y=0n;y<p;y++)if((y*y-(x-e1)*(x-e2)*(x-e3))%p===0n)ct++
    check(ct===n,'order')
  }
  const [[p,m],[q,n]]=k.counts
  check(m===8&&(n===36||n===12)&&n%p&&m%q,'four torsion points')
  const ap=81n*a4-27n*a2*a2,bp=729n*a6-243n*a2*a4+54n*a2**3n,ds=-4n*ap**3n-27n*bp**2n
  check(ds===9n**6n*disc/16n&&ds<10n**84n&&abs(ap)<10n**30n,'short model')
  check(32n*10n**42n*106n**4n<3n*10n**52n,'HH one')
  check(10n**4n*max(16n*10n**60n,256n*10n**56n)<10n**66n,'HH two')
  check(5n*10n**64n*10n**52n*122n*2n*10n**52n<10n**173n,'initial integral log')
  results.push({abc:k.abc,scale:A,roots,model_discriminant:disc,lower_minimal_discriminant:floor,
    conductor_radical_lower_bound:rad,discriminant_factors:k.factors,duplication_coefficient_bound:C,
    good_prime_orders:k.counts,short_coefficients:[ap,bp],short_polynomial_discriminant:ds,
    nonzero_canonical_height_lower:'10^-18',index_upper:'10^51',coefficient_bound:'10^50 sqrt(log X+40)',log_X_upper:'10^173'})
}
console.log(JSON.stringify(results,(_,x)=>typeof x==='bigint'?String(x):x,2))
