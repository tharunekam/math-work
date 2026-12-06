function physical(n,b){return (n>>>1)^(n|(n<<1)|b)}
function phases(s,k){let cs=0,ors=0;for(let i=0;i<k;i++){let g=s&3;cs|=(g&1)<<i;ors|=Number(!!g)<<i;let v=s>>>2,u=0,c=g&1;for(let j=0;j<k-i-1;j++){let h=v>>(2*j)&3;u|=((h&1)*2+(c^Number(!!h)))<<(2*j);c=h&1}s=u}return [cs,ors]}
function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
function read(initial,w,k){let y=initial,s=0;for(let i=0;i<k;i++){let c=w>>i&1;s=4*s+2*c+(y&1);y=physical(y,c)}
let [C,B]=phases(s,k),bits=0;const mask=2**k-1;for(let j=0;j<23;j++){let b=(initial>>(j+k)&1)^parity(B);bits+=b*2**j;let z=B;for(let h=1;h<k;h*=2)z^=z<<h;let v=(z^(b?mask:0))&mask;B=v|C;C=v}
if(bits!==(y%(2**23)))throw Error("incorrect terminal bits");return y}
const records=[];for(let k=1;k<=9;k++){const n=2**k,d=new Set;for(let w=0;w<n;w++)for(let u=0;u<n;u++)d.add(read(u,w,k));for(let v=0;v<512;v++)read((v*65537+3697)%(2**13),v%n,k);records.push({k,all_finite_seed_wall_pairs:n*n,distinct_terminal_rows:d.size,nonzero_far_tail_samples:512})}
console.log(JSON.stringify({depths:records,terminal_bits_per_read:23,total_reads:records.reduce((a,r)=>a+r.all_finite_seed_wall_pairs+r.nonzero_far_tail_samples,0)},null,2));
