// Exact arithmetic certificate. Run with Node, using only standard JavaScript.
const check = (test, name) => { if (!test) throw Error(name) }
const abs = x => x < 0n ? -x : x
const max = (...a) => a.reduce((x,y) => x > y ? x : y)
const product = a => a.reduce((x,y) => x*y, 1n)
const fraction = s => {const a=s.split('/').map(BigInt); return [a[0],a[1]||1n]}
const b=119191n,c=1183924204n,A=b*c
const roots=[-b,-c,-A],a2=b+c+A,a4=A*(1n+b+c),a6=A*A
const points=[["0","141113109798964"],["3572154270","48965030872629326"],["425772128196949/9","17533503847237947203150/27"],["-141113109798964/1249269025","1424978140529967602709453984/44155413688625"],["-148619945145962592993982356571/1357222587612004","30783166374617236482976891172455724645566965/50000761453365208586008"]]
for(const [u,v] of points){
  const [x,B]=fraction(u),[y,H]=fraction(v)
  check(y*y*B**3n===H*H*product(roots.map(e=>x-e*B)), 'input point')
  check(max(abs(x),B)<10n**30n,'input abscissa height')
}
const differences=[roots[0]-roots[1],roots[0]-roots[2],roots[1]-roots[2]]
const disc=product(differences.map(v=>v*v)),delta=16n*disc
const factors=[[2,10],[3,6],[5,2],[7,2],[11,2],[17,2],[19,2],[29,2],[41,2],[43,2],[83,2],[137,2],[271,2],[359,2],[119191,4],[1092181,2]]
for(const [p,e] of factors){
  for(let j=2;j*j<=p;j++)check(p%j!==0,'prime factor')
  check(0<e&&e<12,'minimal valuation')
}
check(product(factors.map(([p,e])=>BigInt(p)**BigInt(e)))===delta,'factorization')
const rad=product(factors.map(([p])=>BigInt(p)))
check(delta>10n**75n&&delta<10n**76n&&rad>10n**30n&&delta<rad**3n,'Szpiro')
const fact=n=>n===0n?1n:n*fact(n-1n)
let exp=0n
for(let i=0n;i<=8n;i++)exp+=7n**i*3n**(8n-i)*(fact(8n)/fact(i))
check(exp>10n*3n**8n*fact(8n),'log(10)<7/3')
check(104613n*9n<10n**6n,'Petsche log')
check(150n*10n**18n>10n**15n*3n**6n*14n**2n,'nonzero height lower bound')
const C=max(1n+2n*abs(a4)+8n*abs(a6)+abs(a4*a4-4n*a2*a6),4n*(1n+abs(a2)+abs(a4)+abs(a6)))
check(C<10n**50n&&70+40<2*8**2,'generator height')
check(8n**5n*(2n*10n**9n)**5n<4n*10n**51n,'lattice index')
check(8n**4n*(2n*10n**9n)**5n<4n*10n**50n,'coefficient')
const a=81n*a4-27n*a2*a2, B=729n*a6-243n*a2*a4+54n*a2**3n
const D=-4n*a**3n-27n*B**2n
check(D===9n**6n*disc,'short discriminant')
check(729n*a6===(3n*a2)**3n+a*3n*a2+B,'constant coefficient')
check(729n*a4===27n*(3n*a2)**2n+9n*a,'linear coefficient')
check(729n*a2===3n*9n**2n*(3n*a2),'quadratic coefficient')
check(D<4n*10n**80n&&D<10n**81n&&abs(a)<10n**30n,'short coefficients')
check(32n*2n*10n**40n*103n**4n<9n*10n**49n,'HH c1')
check(10n**4n*max(16n*10n**60n,256n*10n**54n)<10n**66n,'HH c2')
check(3n*10n**49n+200n<4n*10n**49n,'HH sum')
check(5n*10n**64n*3n*10n**49n*120n*4n*10n**49n<10n**166n,'initial log bound')
const orders={}
for(const p of [13n,23n]){
  check(delta%p!==0n,'good reduction')
  let count=1
  for(let x=0n;x<p;x++)for(let y=0n;y<p;y++)
    if((y*y-product(roots.map(e=>x-e)))%p===0n)count++
  orders[String(p)]=count
}
check(orders['13']===16&&orders['23']===28,'finite reductions')
const result={coefficients:[a2,a4,a6],minimal_discriminant:delta,conductor_radical_lower_bound:rad,
  discriminant_factorization:factors,duplication_height_constant:C,
  reduction_group_orders:orders,short_cubic_coefficients:[a,B],short_polynomial_discriminant:D,
  nonzero_canonical_height_strict_lower:'10^-18',MW_index_strict_upper:'10^51',
  coefficient_prefactor_strict_upper:'10^50',positive_integral_log_X_strict_upper:'10^166'}
console.log(JSON.stringify(result,(_,v)=>typeof v==='bigint'?v.toString():v,2))
