const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)};
const tau=n=>{let c=0;for(let i=1;i*i<=n;i++)if(n%i===0)c+=i*i===n?1:2;return c};
const prime=n=>{if(n<2||n%2===0)return n===2;for(let j=3;j*j<=n;j+=2)if(n%j===0)return false;return true};
const pow=(a,e,m)=>{a%=m;let r=1n;while(e){if(e%2n)r=r*a%m;a=a*a%m;e/=2n}return r};
const ok=x=>{if(!x)throw Error('check failed')};
const squares=[3,5,7].map(m=>[m,[...new Set(Array.from({length:m},(_,s)=>17*s*s%m))].sort((a,b)=>a-b)]);
const cubes=[...new Set(Array.from({length:6},(_,i)=>(i+1)**3%7))].sort((a,b)=>a-b);
ok(JSON.stringify(squares)==='[[3,[0,2]],[5,[0,2,3]],[7,[0,3,5,6]]]');ok(JSON.stringify(cubes)==='[1,6]');
const triples=[];for(let a=1;a<=17;a++)for(let b=1;b<=17;b++)for(let c=1;c<=17;c++)if((a+1)*(b+1)*(c+1)<=17)triples.push([a,b,c]);ok(triples.every(t=>Math.max(...t)<=3&&t.filter(v=>v>1).length<=1));ok(JSON.stringify(triples.filter(t=>2*t.reduce((a,b)=>a*(b+1),1)<=17))==='[[1,1,1]]');
const l=12941,p=404385026761,u=49965201001,M=88604956440,W=360360,L=931170240;ok(M===W*19*l&&prime(l)&&prime(p)&&p%M===u&&gcd(u,M)===1);
ok(17n*2n**18n>15n*19n**3n&&18n**3n<2n*17n**3n);ok(17n*2n**28n>(285n*29n)**2n&&30n**2n<2n*29n**2n);
const k=2n*BigInt(l)**4n-2n;ok(k===56092054132818720n);
// Preserve the exact gap as a JSON integer by serializing it separately below.
const rows=[];for(const m of [L,W*l,L*l]){const n=Number((17n*pow(30n*BigInt(u),BigInt(l-1),BigInt(m))+k)%BigInt(m));for(const v of [p,u+M])ok(n===Number((17n*pow(30n*BigInt(v),BigInt(l-1),BigInt(m))+k)%BigInt(m)));const cutoff=2*tau(m),fails=[];for(let j=1;j<cutoff;j++){let c=2*tau(gcd(n-j,m));if(c>j+2)fails.push([j,c,j+2])}rows.push([m,n,cutoff,fails])}
ok(JSON.stringify(rows)==='[[931170240,661620960,2688,[]],[4663418760,860900040,768,[]],[12050274075840,3894815564640,5376,[[15,32,17]]]]');
console.log(JSON.stringify({squares,cubes,triples,prime_seed:[l,p],progression:[u,M],gap:'GAP',sieves:rows}).replace('"GAP"',k.toString()));
