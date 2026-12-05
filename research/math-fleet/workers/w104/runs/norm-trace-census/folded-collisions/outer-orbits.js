function outerData(p){const m=2*p,q=1n<<BigInt(m),a=q-1n;let rem=a,phi=a,factors=[];for(let i=2n;i*i<=rem;i++)if(rem%i===0n){let k=0;while(rem%i===0n){rem/=i;k++}phi=phi/i*(i-1n);factors.push([String(i),k])}if(rem>1n){phi=phi/rem*(rem-1n);factors.push([String(rem),1])}
function inv(x,M){let r=M,s=x,u=0n,v=1n;while(s){let n=r/s;[r,s]=[s,r-n*s];[u,v]=[v,u-n*v]}if(r!==1n)throw Error('nonunit');return (u%M+M)%M}
function canon(x){let z=x;for(let i=1;i<m;i++){x=x*2n%a;if(x<z)z=x}return String(z)}
const row={inverse:[canon(a-1n)],Gold:[],inverse_Gold:[],Kasami:[],inverse_Kasami:[]};
for(let j=2;j<p;j+=2){let k=1n<<BigInt(j);for(let [s,v] of [['Gold',k+1n],['Kasami',k*k-k+1n]]){row[s].push(canon(v%a));row['inverse_'+s].push(canon(inv(v%a,a)))}}
const vals=Object.values(row).flat();if(new Set(vals).size!==2*p-1)throw Error('positive orbit counts');const bl=1n+(1n<<BigInt(p))*(q+1n),M=q*q-1n;return {p,dimension:4*p,normalized_permutation_orbits:String(phi),factors,ground_orbits:row,remaining_normalized_d:[M-q,bl,inv(bl,M)].map(String)}}

console.log(JSON.stringify(outerData(Number(process.argv[2])),null,2));
