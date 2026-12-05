// Reproduce both rank-three bounds with integer arithmetic.
const cases=[
  {
    "parameter": "213158159",
    "factors": {
      "2": 16,
      "3": 8,
      "5": 6,
      "11": 2,
      "13": 2,
      "17": 2,
      "19": 2,
      "37": 2,
      "41": 2,
      "43": 2,
      "47": 2,
      "89": 2,
      "293": 2,
      "6299": 2,
      "57059": 2,
      "8641547": 2,
      "511579583": 4,
      "545236813029236401": 2
    },
    "orders": [
      [
        7,
        12
      ],
      [
        23,
        32
      ]
    ]
  },
  {
    "parameter": "450616248767",
    "factors": {
      "2": 20,
      "3": 8,
      "5": 2,
      "7": 2,
      "19": 2,
      "23": 2,
      "31": 2,
      "37": 2,
      "43": 2,
      "73": 4,
      "101": 2,
      "151": 2,
      "197": 2,
      "349": 4,
      "599": 2,
      "857": 2,
      "967": 2,
      "5081": 2,
      "6779": 2,
      "1845521": 2,
      "212246143": 4,
      "1901852597": 2,
      "7588763873": 2,
      "675924373151": 2
    },
    "orders": [
      [
        11,
        16
      ],
      [
        17,
        20
      ]
    ]
  }
]
// Full prime factorization of p-1 and order witnesses, recursively down to 2.
const certificates={"3":[["2",1,"2"]],"5":[["2",2,"2"]],"7":[["2",1,"3"],["3",1,"2"]],"11":[["2",1,"2"],["5",1,"2"]],"13":[["2",2,"2"],["3",1,"2"]],"17":[["2",4,"3"]],"19":[["2",1,"2"],["3",2,"2"]],"23":[["2",1,"5"],["11",1,"2"]],"29":[["2",2,"2"],["7",1,"2"]],"31":[["2",1,"3"],["3",1,"3"],["5",1,"2"]],"37":[["2",2,"2"],["3",2,"2"]],"41":[["2",3,"3"],["5",1,"2"]],"43":[["2",1,"2"],["3",1,"3"],["7",1,"2"]],"47":[["2",1,"5"],["23",1,"2"]],"53":[["2",2,"2"],["13",1,"2"]],"59":[["2",1,"2"],["29",1,"2"]],"67":[["2",1,"2"],["3",1,"2"],["11",1,"2"]],"73":[["2",3,"5"],["3",2,"2"]],"79":[["2",1,"3"],["3",1,"2"],["13",1,"2"]],"83":[["2",1,"2"],["41",1,"2"]],"89":[["2",3,"3"],["11",1,"2"]],"101":[["2",2,"2"],["5",2,"2"]],"107":[["2",1,"2"],["53",1,"2"]],"109":[["2",2,"2"],["3",3,"3"]],"127":[["2",1,"3"],["3",2,"3"],["7",1,"2"]],"131":[["2",1,"2"],["5",1,"2"],["13",1,"2"]],"149":[["2",2,"2"],["37",1,"2"]],"151":[["2",1,"3"],["3",1,"2"],["5",2,"3"]],"167":[["2",1,"5"],["83",1,"2"]],"191":[["2",1,"7"],["5",1,"2"],["19",1,"2"]],"197":[["2",2,"2"],["7",2,"2"]],"239":[["2",1,"7"],["7",1,"2"],["17",1,"2"]],"269":[["2",2,"2"],["67",1,"2"]],"293":[["2",2,"2"],["73",1,"2"]],"349":[["2",2,"2"],["3",1,"2"],["29",1,"2"]],"599":[["2",1,"7"],["13",1,"2"],["23",1,"2"]],"607":[["2",1,"3"],["3",1,"2"],["101",1,"2"]],"857":[["2",3,"3"],["107",1,"2"]],"967":[["2",1,"3"],["3",1,"2"],["7",1,"2"],["23",1,"2"]],"1381":[["2",2,"2"],["3",1,"2"],["5",1,"2"],["23",1,"2"]],"1423":[["2",1,"3"],["3",2,"3"],["79",1,"2"]],"1451":[["2",1,"2"],["5",2,"2"],["29",1,"2"]],"1913":[["2",3,"3"],["239",1,"2"]],"2339":[["2",1,"2"],["7",1,"2"],["167",1,"2"]],"2861":[["2",2,"2"],["5",1,"2"],["11",1,"2"],["13",1,"2"]],"3389":[["2",2,"2"],["7",1,"3"],["11",2,"2"]],"3821":[["2",2,"2"],["5",1,"3"],["191",1,"2"]],"5081":[["2",3,"3"],["5",1,"2"],["127",1,"2"]],"5669":[["2",2,"2"],["13",1,"3"],["109",1,"2"]],"6299":[["2",1,"2"],["47",1,"2"],["67",1,"2"]],"6779":[["2",1,"2"],["3389",1,"2"]],"7643":[["2",1,"2"],["3821",1,"2"]],"8707":[["2",1,"2"],["3",1,"5"],["1451",1,"2"]],"17167":[["2",1,"3"],["3",1,"2"],["2861",1,"2"]],"24859":[["2",1,"2"],["3",2,"2"],["1381",1,"2"]],"32983":[["2",1,"3"],["3",1,"2"],["23",1,"2"],["239",1,"2"]],"57059":[["2",1,"2"],["47",1,"2"],["607",1,"2"]],"136057":[["2",3,"5"],["3",1,"2"],["5669",1,"2"]],"171671":[["2",1,"11"],["5",1,"2"],["17167",1,"2"]],"1845521":[["2",4,"3"],["5",1,"2"],["17",1,"2"],["23",1,"2"],["59",1,"2"]],"8641547":[["2",1,"2"],["131",1,"2"],["32983",1,"2"]],"212246143":[["2",1,"3"],["3",1,"2"],["1423",1,"2"],["24859",1,"2"]],"255789791":[["2",1,"11"],["5",1,"2"],["149",1,"2"],["171671",1,"2"]],"511579583":[["2",1,"5"],["255789791",1,"2"]],"1901852597":[["2",2,"2"],["7",1,"2"],["29",1,"2"],["269",1,"2"],["8707",1,"2"]],"545236813029236401":[["2",4,"7"],["3",2,"2"],["5",2,"2"],["47",1,"2"],["6299",1,"2"],["511579583",1,"2"]],"7588763873":[["2",5,"3"],["53",1,"2"],["1913",1,"2"],["2339",1,"2"]],"675924373151":[["2",1,"11"],["5",2,"2"],["13",1,"2"],["7643",1,"2"],["136057",1,"2"]]}
const requireThat=(condition,description)=>{if(!condition)throw Error(description)}
const gcd=(a,b)=>b?gcd(b,a%b):a
const abs=x=>x<0n?-x:x
const max=(...v)=>v.reduce((a,b)=>a>b?a:b)
const powMod=(a,k,n)=>{let r=1n;while(k){if(k%2n)r=r*a%n;a=a*a%n;k/=2n}return r}
const verified=new Set(['2'])
function prime(p){
  if(verified.has(String(p)))return
  const rows=certificates[p]
  requireThat(rows&&p>2n,'missing prime certificate')
  let product=1n
  for(const [qstr,e,astr] of rows){
    const q=BigInt(qstr),a=BigInt(astr)
    requireThat(q<p&&e>0,'descending certificate')
    prime(q)
    product*=q**BigInt(e)
    requireThat(powMod(a,p-1n,p)===1n&&gcd(powMod(a,(p-1n)/q,p)+p-1n,p)===1n,'Lucas witness')
  }
  requireThat(product===p-1n,'complete p-1 factorization')
  verified.add(String(p))
}
function sqrt(n){
  if(n===0n)return n
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2)),b
  while((b=(a+n/a)/2n)<a)a=b
  return a
}
const results=[]
for(const test of cases){
  const t=BigInt(test.parameter),b=12n*t+7n,c=12n*t*t+19n*t+8n,A=b*c
  const curve=x=>(x+b)*(x+c)*(x+A)
  const a2=b+c+A,a4=A*(1n+b+c),a6=A*A
  const delta=16n*(b*c*(c-b)*(c-1n)*(b-1n))**2n
  let reconstructed=1n,radical=1n,floor=1n
  for(const [str,e] of Object.entries(test.factors)){
    const p=BigInt(str);prime(p);reconstructed*=p**BigInt(e)
    if(e%12){radical*=p;floor*=p**BigInt(e%12)}
  }
  requireThat(reconstructed===delta,'complete discriminant factorization')
  requireThat(floor>10n**75n&&delta<radical**3n,'Petsche inputs')
  requireThat(104613n*9n<10n**6n&&150n*10n**18n>10n**15n*3n**6n*14n**2n,'height lower bound')
  const s=sqrt(33n*t*t+46n*t+17n)
  requireThat(s*s===33n*t*t+46n*t+17n&&(21n*t+13n+3n*s)%2n===0n,'Pell mark')
  const coordinates=[0n,4n*t+1n,(21n*t+13n+3n*s)/2n].map(x=>{
    const X=A*x,Y=sqrt(curve(X))
    requireThat(Y*Y===curve(X)&&X<10n**51n,'generator coordinate')
    return [X,Y]
  })
  const C=max(1n+2n*abs(a4)+8n*abs(a6)+abs(a4*a4-4n*a2*a6),4n*(1n+abs(a2)+abs(a4)+abs(a6)))
  requireThat(C<10n**(t===213158159n?90n:125n)&&125n*7n<100n*9n,'doubling')
  requireThat(51n*7n/3n+100n<2n*12n**2n,'generator norm')
  requireThat(12n**3n*(2n*10n**9n)**3n<4n*10n**31n,'index')
  requireThat(12n**2n*(2n*10n**9n)**3n<4n*10n**30n,'coefficient')
  for(const [p0,order] of test.orders){
    const p=BigInt(p0);prime(p)
    requireThat(delta%p!==0n,'good reduction')
    let count=1
    for(let x=0n;x<p;x++)for(let y=0n;y<p;y++)if((y*y-curve(x))%p===0n)count++
    requireThat(count===order,'reduction point count')
  }
  const [[p1,n1],[p2,n2]]=test.orders
  requireThat(gcd(BigInt(n1),BigInt(n2))===4n&&n1%p2&&n2%p1,'torsion')
  const ap=81n*a4-27n*a2*a2,bp=729n*a6-243n*a2*a4+54n*a2**3n,ds=-4n*ap**3n-27n*bp**2n
  requireThat(ds===9n**6n*delta/16n&&ds<10n**203n&&abs(ap)<10n**77n,'short coefficients')
  requireThat(32n*4n*10n**101n*246n**4n<3n*10n**114n,'HH constant one')
  requireThat(10n**4n*max(16n*10n**154n,256n*10n**136n)<10n**160n,'HH constant two')
  requireThat(5n*10n**64n*10n**114n*266n*2n*10n**114n<10n**300n,'HH initial log')
  results.push({t,s,b,c,A,generators:coordinates,model_discriminant:delta,minimal_discriminant_lower_bound:floor,conductor_radical_lower_bound:radical,
    duplication_height_constant:C,good_prime_orders:test.orders,short_cubic_coefficients:[ap,bp],short_discriminant:ds,
    nonzero_height_strict_lower:'10^-18',MW_index_strict_upper:'10^31',coefficient_bound:'10^30 sqrt(log X + 100)',positive_integral_log_X_strict_upper:'10^300'})
}
console.log(JSON.stringify(results,(_,v)=>typeof v==='bigint'?v.toString():v,2))
